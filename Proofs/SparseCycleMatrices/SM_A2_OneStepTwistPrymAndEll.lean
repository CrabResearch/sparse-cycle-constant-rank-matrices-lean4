import Proofs.SparseCycleMatrices.SM_A1_ImageBundleAndDegreeBounds
import Mathlib.RingTheory.PowerSeries.Exp
import Mathlib.RingTheory.PowerSeries.Expand
import Mathlib.RingTheory.LocalRing.Module
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.RingTheory.TensorProduct.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Asymptotics.Ring
import Mathlib.Data.Nat.Digits.Lemmas

/-!
# Paper J, §§4, 5 and 7

Coordinates in the projection are translated *before* testing dominance.
For the exponential arc the translation is by z(x) - 1. Thus the variables
in the elimination polynomial evaluate to pure exponentials. All orders
below are orders of formal power series, including after ramification.

The geometric hypotheses for the applications are explicit. In §4 they
are SM_A1's presentation and intersection inputs, linear projection of
a single prime and the multisection trace. The twist argument takes the
central Hilbert formula and spanning by restricted monomials. In §5 the
Gram matrix is the input from the class formula. In §7 OrdinaryModel
records the split cohomology and spread of the twisted line bundles.
ArithmeticCover is used only in the separate low-cost assertion.
-/

noncomputable section
open MvPolynomial Proofs.SparseCycleMatrices.SM_A1
open scoped Classical Matrix TensorProduct

namespace Proofs.SparseCycleMatrices.SM_A2

set_option maxHeartbeats 800000
variable {a b d e e₀ m s A D N h r : ℕ}

abbrev Poly (b : ℕ) := MvPolynomial (Fin b) ℂ
abbrev Series := PowerSeries ℂ

/-! ## The exponential arc and its polynomial alternative -/

def wave (z : ℂ) : Series := PowerSeries.rescale z (PowerSeries.exp ℂ)

private theorem wave_zero : wave 0 = 1 := by
  simp [wave]

private theorem wave_add (x y : ℂ) : wave (x+y) = wave x * wave y :=
  (PowerSeries.exp_mul_exp_eq_exp_add x y).symm

private theorem wave_nsmul (z : ℂ) (k : ℕ) : wave (k • z) = wave z ^ k := by
  induction k with
  | zero => simp [wave_zero]
  | succ n ih => rw [succ_nsmul, wave_add, ih, pow_succ]

def freq (z : Fin b → ℂ) (v : Fin b →₀ ℕ) := ∑ i, v i • z i

theorem freq_injective {z : Fin b → ℂ} (hz : LinearIndependent ℚ z) :
    Function.Injective (freq z) := by
  intro v w he
  have hs : ∑ i, ((v i : ℚ) - (w i : ℚ)) • z i = 0 := by
    simp only [sub_smul, Nat.cast_smul_eq_nsmul, Finset.sum_sub_distrib]
    exact sub_eq_zero.mpr he
  exact Finsupp.ext fun i => Nat.cast_injective (R := ℚ)
    (sub_eq_zero.mp (Fintype.linearIndependent_iff.mp hz _ hs i))

private theorem wave_monomial (z : Fin b → ℂ) (v : Fin b →₀ ℕ) (c : ℂ) :
    aeval (fun i => wave (z i)) (monomial v c) = PowerSeries.C c * wave (freq z v) := by
  rw [aeval_monomial, Finsupp.prod_pow]
  have aux (t : Finset (Fin b)) : (∏ i ∈ t, wave (z i) ^ v i) =
      wave (∑ i ∈ t, v i • z i) := by
    induction t using Finset.induction_on with
    | empty => simp [wave_zero]
    | @insert i t hi ih => rw [Finset.prod_insert hi, Finset.sum_insert hi, ih,
        wave_add, wave_nsmul]
  rw [aux]
  rfl

/-- A nonzero polynomial with n terms cannot have its first n
coefficients vanish on this arc. -/
theorem exponential_contact {z : Fin b → ℂ} (hz : LinearIndependent ℚ z)
    (p : Poly b) (hp : p ≠ 0) :
    ∃ k < p.support.card, PowerSeries.coeff k (aeval (fun i => wave (z i)) p) ≠ 0 := by
  let t := p.support
  let u : Fin t.card ≃ t := (Fintype.equivFinOfCardEq (Fintype.card_coe t)).symm
  let f (i : Fin t.card) := freq z (u i).val
  let v (i : Fin t.card) := p.coeff (u i).val
  have inj : Function.Injective f := fun _ _ h =>
    u.injective (Subtype.ext (freq_injective hz h))
  have expn : aeval (fun i => wave (z i)) p =
      ∑ i, PowerSeries.C (v i) * wave (f i) := by
    conv_lhs => rw [p.as_sum, map_sum, ← Finset.sum_attach]
    change (∑ w : t, aeval (fun i => wave (z i)) (monomial w.val (p.coeff w.val))) = _
    rw [← Equiv.sum_comp u]
    exact Finset.sum_congr rfl fun i _ => wave_monomial _ _ _
  by_contra! h
  have hv : v = 0 := by
    apply Matrix.eq_zero_of_forall_pow_sum_mul_pow_eq_zero inj
    intro k
    have hk := h k.val k.isLt
    rw [expn, map_sum] at hk
    simp only [PowerSeries.coeff_C_mul, wave, PowerSeries.coeff_rescale,
      ← mul_assoc, ← Finset.sum_mul] at hk
    exact (mul_eq_zero.mp hk).resolve_right (by
      rw [PowerSeries.coeff_exp]
      exact (map_ne_zero_iff _ (algebraMap ℚ ℂ).injective).mpr (by positivity))
  obtain ⟨w, hw⟩ := Finset.nonempty_iff_ne_empty.mpr (mt support_eq_empty.mp hp)
  obtain ⟨j, hj⟩ := u.surjective ⟨w, hw⟩
  exact mem_support_iff.mp hw (by simpa [v, hj] using congrFun hv j)

theorem terms_le_choose (p : Poly b) (hd : p.totalDegree ≤ r) :
    p.support.card ≤ (b+r).choose b := by
  let f (v : p.support) : BoundedExp b r := ⟨v.val, (le_totalDegree v.property).trans hd⟩
  have hc := Fintype.card_le_of_injective f
    (fun _ _ hv => Subtype.ext (congrArg (fun w : BoundedExp b r => w.val) hv))
  rw [Fintype.card_coe, Fintype.card_congr (pad b r), Sym.card_sym_eq_choose,
    Fintype.card_fin, show b+1+r-1 = b+r by omega, ← Nat.choose_symm_of_eq_add
      (show b+r = b+r from rfl)] at hc
  exact hc

/-- Contact budget for a chosen arc, in translated coordinates. -/
def Contact (y : Fin b → Series) (r L : ℕ) : Prop :=
  ∀ p : Poly b, p ≠ 0 → p.totalDegree ≤ r → ∃ k ≤ L, PowerSeries.coeff k (aeval y p) ≠ 0

theorem ramified_contact {z : Fin b → ℂ} (hz : LinearIndependent ℚ z) (hh : 0 < h)
    (r : ℕ) : Contact (fun i => PowerSeries.expand h hh.ne' (wave (z i))) r
      (h * ((b+r).choose b - 1)) := by
  intro p hp hd
  obtain ⟨k, hk, hn⟩ := exponential_contact hz p hp
  have hl := hk.trans_le (terms_le_choose p hd)
  refine ⟨h*k, Nat.mul_le_mul_left _ (by omega), ?_⟩
  have he : aeval (fun i => PowerSeries.expand h hh.ne' (wave (z i))) =
      (PowerSeries.expand h hh.ne').comp (aeval (fun i => wave (z i))) := by ext; simp
  rwa [he, AlgHom.comp_apply, PowerSeries.coeff_expand_mul]

open List in
private theorem digit_facts (B : ℕ) (hB : 1 < B) (p : Poly b) (hd : p.totalDegree < B) :
    let code (v : Fin b →₀ ℕ) := ∑ i, (B ^ i.val) * v i
    (∀ v ∈ p.support, code v < B ^ b) ∧ Set.InjOn code (p.support : Set _) := by
  intro code
  have he (v : Fin b →₀ ℕ) : Nat.ofDigits B (ofFn v) = code v := by
    simp only [Nat.ofDigits_eq_sum_mapIdx, mapIdx_eq_ofFn, get_ofFn, length_ofFn,
      Fin.val_cast, mul_comm, sum_ofFn, code]
    rfl
  have small (v : Fin b →₀ ℕ) (hv : v ∈ p.support) : ∀ x ∈ ofFn v, x < B := by
    intro x hx
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hx
    exact ((monomial_le_degreeOf i hv).trans (degreeOf_le_totalDegree p i)).trans_lt hd
  simp only [← he]
  exact ⟨fun v hv => by simpa using Nat.ofDigits_lt_base_pow_length hB (small v hv),
    fun v hv w hw eq => Finsupp.ext (congrFun (ofFn_inj.mp
      (Nat.ofDigits_inj_of_len_eq hB (by simp) (small v hv) (small w hw) (by rw [he, he, eq]))))⟩

theorem polynomial_contact (hR : 0 < r) :
    Contact (fun i : Fin b => PowerSeries.X ^ ((r+1)^i.val)) r ((r+1)^b-1) := by
  intro p hp hd
  let code (v : Fin b →₀ ℕ) := ∑ i, ((r+1) ^ i.val) * v i
  obtain ⟨small, inj⟩ := digit_facts (r+1) (by omega) p (by omega)
  obtain ⟨v, hv⟩ := Finset.nonempty_iff_ne_empty.mpr (mt support_eq_empty.mp hp)
  refine ⟨code v, Nat.le_sub_one_of_lt (small v hv), ?_⟩
  conv_lhs => rw [p.as_sum, map_sum, map_sum]
  rw [Finset.sum_eq_single_of_mem v hv]
  · rw [aeval_monomial, Finsupp.prod_pow]
    simp only [← pow_mul, Finset.prod_pow_eq_pow_sum]
    change PowerSeries.coeff (code v) (PowerSeries.C (p.coeff v) * PowerSeries.X ^ code v) ≠ 0
    rw [PowerSeries.coeff_C_mul_X_pow, ite_eq_left rfl]
    exact mem_support_iff.mp hv
  · intro w hw hne
    rw [aeval_monomial, Finsupp.prod_pow]
    simp only [← pow_mul, Finset.prod_pow_eq_pow_sum]
    change PowerSeries.coeff (code v) (PowerSeries.C (p.coeff w) * PowerSeries.X ^ code w) = 0
    rw [PowerSeries.coeff_C_mul_X_pow, ite_eq_right (fun eq => hne (inj hw hv eq.symm))]

/-- The exponents in this one polynomial arc use only the two upper
bounds. Its contact estimate works for every smaller pair of budgets
in `finite_test`, with no ramification. -/
theorem budget_contact (m b a d A : ℕ) {E S : ℕ} (he : e ≤ E) (hs : s ≤ S) :
    let r := R m S d (D_e A a d E)
    Contact (fun i : Fin b => PowerSeries.X ^ ((r+1)^i.val))
      (R m s d (D_e A a d e)) ((r+1)^b-1) := by
  intro r
  have hD : D_e A a d e ≤ D_e A a d E :=
    Nat.mul_le_mul_left _ (Nat.add_le_add_left (Nat.choose_le_choose _
      (Nat.add_le_add_right (Nat.mul_le_mul_left _ he) _)) _)
  have hR : R m s d (D_e A a d e) ≤ r :=
    Nat.mul_le_mul (Nat.pow_le_pow_left hD _)
      (Nat.pow_le_pow_right (by unfold l; omega) (Nat.add_le_add_left hs _))
  have hr : 0 < r := Nat.mul_pos (Nat.pow_pos (degree_growth A a d E).1)
    (Nat.pow_pos (by unfold l; omega))
  exact fun p hp hd => polynomial_contact hr p hp (hd.trans hR)

/-- Passage to an order-N quotient, retaining nilpotents. -/
theorem jet_contact {T : Type} [CommRing T] [Algebra ℂ T] (π : Series →ₐ[ℂ] T)
    (hπ : ∀ g, π g = 0 → PowerSeries.X ^ N ∣ g)
    {g : Series} {k n : ℕ} (hk : PowerSeries.coeff k g ≠ 0)
    (hz : π g ^ n = 0) : N ≤ n*k := by
  rw [← map_pow] at hz
  have hle := PowerSeries.nat_le_order _ N (PowerSeries.X_pow_dvd_iff.mp (hπ _ hz))
  rw [PowerSeries.order_pow, nsmul_eq_mul] at hle
  have hu := PowerSeries.order_le k hk
  exact ENat.natCast_le_natCast.mp (hle.trans (by
    rw [Nat.cast_mul]; exact mul_le_mul_of_nonneg_left hu (by simp)))

/-! ## Projection in the graph embedding -/

def linearSlot (hD : 1 ≤ D) (i : Fin m) : GraphVars m s D :=
  .inl ⟨⟨Finsupp.single i 1, by simpa using hD⟩, by
    intro eq
    have := congrArg (fun v : BoundedExp m D => v.val i) eq
    simp [origin] at this⟩

theorem q_pos (hm : 0 < m) (hD : 1 ≤ D) : 0 < q m s D := by
  rw [← graph_count]
  exact Fintype.card_pos_iff.mpr ⟨linearSlot hD ⟨0, hm⟩⟩

def coords (s : ℕ) (hD : 1 ≤ D) (z : Fin b → Fin m → ℂ) (shift : Fin b → ℂ)
    (j : Fin b) : GraphRing ℂ m s D :=
  (∑ i, C (z j i) * X (linearSlot hD i)) - C (shift j)

theorem coords_linear (z : Fin b → Fin m → ℂ) (shift : Fin b → ℂ) (hD : 1 ≤ D) (j : Fin b) :
    (coords s hD z shift j).totalDegree ≤ 1 := by
  refine (totalDegree_sub ..).trans (max_le (totalDegree_finsetSum_le ?_) (by simp))
  exact fun _ _ => (totalDegree_mul ..).trans (by simp)

/-- The geometric elimination input, for a single prime under any affine-linear
projection. The zero contraction is precisely dominance in the chosen coordinates. -/
def LinearProjection (σ : Type) [Fintype σ] (b : ℕ) : Prop :=
  ∀ (Q : Ideal (Aff ℂ σ)), Q.IsPrime → ∀ w : Fin b → Aff ℂ σ,
    (∀ j, (w j).totalDegree ≤ 1) → Q.comap (aeval (R := ℂ) w).toRingHom ≠ ⊥ →
    ∃ p : Poly b, p ≠ 0 ∧ p.totalDegree ≤ projectiveDegree Q ∧ aeval w p ∈ Q

theorem component_product {σ : Type} [Fintype σ] (pr : LinearProjection σ b)
    (w : Fin b → Aff ℂ σ) (hw : ∀ j, (w j).totalDegree ≤ 1)
    (t : Finset (Ideal (Aff ℂ σ))) (ht : ∀ Q ∈ t, Q.IsPrime)
    (hn : ∀ Q ∈ t, Q.comap (aeval (R := ℂ) w).toRingHom ≠ ⊥) :
    ∃ p : Poly b, p ≠ 0 ∧ p.totalDegree ≤ ∑ Q ∈ t, projectiveDegree Q ∧
      ∀ Q ∈ t, aeval w p ∈ Q := by
  have he (Q : Ideal (Aff ℂ σ)) : ∃ p : Poly b,
      p ≠ 0 ∧ (Q ∈ t → p.totalDegree ≤ projectiveDegree Q ∧ aeval w p ∈ Q) := by
    by_cases h : Q ∈ t
    · obtain ⟨p, hp, hd, hm⟩ := pr Q (ht Q h) w hw (hn Q h)
      exact ⟨p, hp, fun _ => ⟨hd, hm⟩⟩
    exact ⟨1, one_ne_zero, fun h' => (h h').elim⟩
  choose f hf hb using he
  refine ⟨∏ Q ∈ t, f Q, Finset.prod_ne_zero_iff.mpr (fun Q _ => hf Q),
    (totalDegree_finsetProd ..).trans (Finset.sum_le_sum fun Q hQ => (hb Q hQ).1), ?_⟩
  intro Q hQ
  rw [map_prod, ← Finset.prod_erase_mul _ _ hQ]
  exact Q.mul_mem_left _ (hb Q hQ).2

section FiniteJet
variable {T Z : Type} [CommRing T] [Algebra ℂ T] [IsLocalRing T]
  [AddCommGroup Z] [Module T Z]

def specialize (x : Fin m → T) (u : Fin s → T) : Bi ℂ m s →+* T :=
  eval₂Hom (eval₂Hom (algebraMap ℂ T) x) u

def mark (D : ℕ) (x : Fin m → T) (u : Fin s → T) : Ideal (GraphRing ℂ m s D) :=
  RingHom.ker ((IsLocalRing.residue T).comp ((specialize x u).comp (graphMap ℂ m s D)))

omit [IsLocalRing T] in
theorem coords_eval (x : Fin m → T) (u : Fin s → T) (z : Fin b → Fin m → ℂ)
    (shift : Fin b → ℂ) (hD : 1 ≤ D) (π : Series →ₐ[ℂ] T) (y : Fin b → Series)
    (hy : ∀ j, (∑ i, algebraMap ℂ T (z j i) * x i) - algebraMap ℂ T (shift j) = π (y j))
    (p : Poly b) :
    specialize x u (graphMap ℂ m s D (aeval (coords s hD z shift) p)) = π (aeval y p) := by
  have he : ((specialize x u).comp (graphMap ℂ m s D)).comp
      (aeval (R := ℂ) (coords s hD z shift)).toRingHom = π.toRingHom.comp (aeval (R := ℂ) y).toRingHom := by
    ext k
    · simp [specialize, graphMap]
      exact (π.commutes k).symm
    · have hx (i : Fin m) : graphMap ℂ m s D (X (linearSlot hD i)) = C (X i) := by
        simp [graphMap, linearSlot, X]
      have hC (v : ℂ) : graphMap ℂ m s D (C v) = C (C v) := eval₂Hom_C ..
      simpa [specialize, coords, hx, hC] using hy k
  exact DFunLike.congr_fun he p

/-- Closed rank condition on the actual jet. The section map is allowed
to have a nontrivial kernel, even on a nonreduced test ring. -/
def LargeOnJet (M : SquareForms T a d) (e : ℕ) (res : (Row a d e → T) →ₗ[T] Z) :=
  ∀ z : Selection d, res (fun i => (M.submatrix z.1 z.2).det.coeff
    (Sym.equivNatSum _ _ i).val) = 0

omit [IsLocalRing T] in
theorem pencil_vanish (M : SquareForms T a d) (P : Presentation ℂ m s a d A e₀ e)
    (he : e₀ ≤ e) (x : Fin m → T) (hb : ∀ f ∈ P.base, eval₂Hom (algebraMap ℂ T) x f = 0)
    (res : (Row a d e → T) →ₗ[T] Z)
    (hres : LinearMap.ker res = columns (P.G.map (eval₂Hom (algebraMap ℂ T) x)))
    (hl : LargeOnJet M e res) {u : Fin s → T} {F : Fin s → SquareForms ℂ a d}
    (heq : Expands M u F) : LargeVanish P F (specialize x u) := by
  have hbase (f : Poly m) : specialize x u (C f) = eval₂Hom (algebraMap ℂ T) x f :=
    eval₂Hom_C ..
  have hg : (P.G.map C).map (specialize x u) = P.G.map (eval₂Hom (algebraMap ℂ T) x) := by
    ext i j
    exact hbase _
  rw [← equations_base_change P F he, section_test P F he _ (fun f hf =>
    (hbase f).trans (hb f hf)) res (by rw [hg, hres])]
  intro z
  have hdet : map (specialize x u) (largeMinor m F z) = (M.submatrix z.1 z.2).det := by
    let ψ : MvPolynomial (Fin (a+1)) (Bi ℂ m s) →+* MvPolynomial (Fin (a+1)) T :=
      map (specialize x u)
    let B : Matrix (Fin (d+1)) (Fin (d+1)) (MvPolynomial (Fin (a+1)) (Bi ℂ m s)) :=
      Matrix.of fun i j => pencilEntry m (fun t => F t (z.1 i) (z.2 j))
    refine (RingHom.map_det (R := MvPolynomial (Fin (a+1)) (Bi ℂ m s))
      (S := MvPolynomial (Fin (a+1)) T) ψ B).trans ?_
    apply congrArg Matrix.det
    apply Matrix.ext
    intro i j
    exact specialize_pencil heq x _ _
  rw [hdet]
  exact hl z

/-- The output retains the actual minimal prime, the realizing pencil,
its homogeneous degrees, the marked point and the zero contraction. -/
def DominantPencil (M : SquareForms T a d) (P : Presentation ℂ m s a d A e₀ e)
    (x : Fin m → T) (z : Fin b → Fin m → ℂ) (shift : Fin b → ℂ) : Prop :=
  let D := D_e A a d e
  let w := coords s (degree_growth A a d e).1 z shift
  ∃ (u : Fin s → T) (F : Fin s → SquareForms ℂ a d),
    Expands M u F ∧ (∀ t i j, (F t i j).IsHomogeneous e) ∧
    LargeVanish P F (specialize x u) ∧
    ∃ Q ∈ components (graphIdeal D (equations P F)),
      Q ≤ mark D x u ∧ Q.comap (aeval (R := ℂ) w).toRingHom = ⊥

theorem finite_test (M : SquareForms T a d) (hm : 0 < m)
    (hom : ∀ i j, (M i j).IsHomogeneous e)
    (P : Presentation ℂ m (width ℂ M e) a d A e₀ e) (he : e₀ ≤ e)
    (G : GraphGeometry ℂ m (width ℂ M e) (D_e A a d e))
    (pr : LinearProjection (GraphVars m (width ℂ M e) (D_e A a d e)) b)
    (x : Fin m → T) (hb : ∀ f ∈ P.base, eval₂Hom (algebraMap ℂ T) x f = 0)
    (res : (Row a d e → T) →ₗ[T] Z)
    (hres : LinearMap.ker res = columns (P.G.map (eval₂Hom (algebraMap ℂ T) x)))
    (hl : LargeOnJet M e res) (z : Fin b → Fin m → ℂ) (shift : Fin b → ℂ)
    (π : Series →ₐ[ℂ] T) (hπ : ∀ g, π g = 0 → PowerSeries.X ^ N ∣ g)
    (y : Fin b → Series)
    (hy : ∀ j, (∑ i, algebraMap ℂ T (z j i) * x i) - algebraMap ℂ T (shift j) = π (y j))
    {L : ℕ} (hc : Contact y (R m (width ℂ M e) d (D_e A a d e)) L)
    (hN : radicalExponent m (width ℂ M e) d (D_e A a d e) * L < N) :
    0 < q m (width ℂ M e) (D_e A a d e) ∧ DominantPencil M P x z shift := by
  let s := width ℂ M e
  let D := D_e A a d e
  have hD := (degree_growth A a d e).1
  obtain ⟨u, F, hExp, hF⟩ := width_attained (K := ℂ) M hom
  have hφ := pencil_vanish M P he x hb res hres hl hExp
  have hp : (mark D x u).IsPrime := RingHom.ker_isPrime _
  have hu : ∀ f ∉ mark D x u, IsUnit (specialize x u (graphMap ℂ m s D f)) :=
    fun _ hf => (IsLocalRing.residue_ne_zero_iff_isUnit _).mp
      (fun heq => hf (RingHom.mem_ker.mpr heq))
  obtain ⟨hd, kill⟩ := incidence_jet P F he G _ hφ _ hp hu
  refine ⟨q_pos hm hD, u, F, hExp, hF, hφ, ?_⟩
  by_contra! hn
  let t := (components (graphIdeal D (equations P F))).filter (fun Q => Q ≤ mark D x u)
  obtain ⟨p, hne, hdeg, hvan⟩ := component_product pr (coords s hD z shift)
    (coords_linear z shift hD) t
    (fun _ h => (mem_components.mp (Finset.mem_filter.mp h).1).isPrime)
    (fun Q h => hn Q (Finset.mem_filter.mp h).1 (Finset.mem_filter.mp h).2)
  have hz := kill _ hvan
  rw [coords_eval x u z shift hD π y hy] at hz
  obtain ⟨k, hk, hcoeff⟩ := hc p hne (hdeg.trans hd)
  exact hN.not_ge ((jet_contact π hπ hcoeff hz).trans (Nat.mul_le_mul_left _ hk))


/-- The open rank condition on the support of the special fibre. -/
def SmallOnCentre (M : SquareForms T a d)
    (points : Set (Fin (a+1) → IsLocalRing.ResidueField T)) : Prop :=
  ∀ v ∈ points, ∃ z : SmallIndex d,
    eval₂Hom (IsLocalRing.residue T) v (M.submatrix z.1 z.2).det ≠ 0

variable {H Cy : Type} [AddCommGroup H] [Module ℚ H] [AddCommGroup Cy] [Module ℚ Cy]

/-- The geometric input from §2: a finite étale multisection, with the
central character transported to each sheet and the trace realized by
a cycle after closure. This law is independent of β, N and the arc. -/
def SheetTrace (P : Presentation ℂ m s a d A e₀ e)
    (x : Fin m → T) (z : Fin b → Fin m → ℂ) (shift : Fin b → ℂ)
    (points : Set (Fin (a+1) → IsLocalRing.ResidueField T))
    (ch : SquareForms T a d → H) (cl : Cy →ₗ[ℚ] H) : Prop :=
  ∀ M, SmallOnCentre M points → DominantPencil M P x z shift →
    ∃ (n : ℕ) (_ : 0 < n) (sheet : Fin n → H) (Cyc : Cy),
      (∀ j, sheet j = ch M) ∧ cl Cyc = ∑ j, sheet j

/-- Proposition 4. The section class β is identified by its value at the
centre (the restriction map cl is on total-space rational cycles). -/
theorem prop_onestep (M : SquareForms T a d) (hm : 0 < m) (hh : 0 < h)
    (hom : ∀ i j, (M i j).IsHomogeneous e)
    (P : Presentation ℂ m (width ℂ M e) a d A e₀ e) (he : e₀ ≤ e)
    (G : GraphGeometry ℂ m (width ℂ M e) (D_e A a d e))
    (pr : LinearProjection (GraphVars m (width ℂ M e) (D_e A a d e)) b)
    (x : Fin m → T) (hb : ∀ f ∈ P.base, eval₂Hom (algebraMap ℂ T) x f = 0)
    (res : (Row a d e → T) →ₗ[T] Z)
    (hres : LinearMap.ker res = columns (P.G.map (eval₂Hom (algebraMap ℂ T) x)))
    (hl : LargeOnJet M e res) (z : Fin b → Fin m → ℂ) (centre lam : Fin b → ℂ)
    (hlam : LinearIndependent ℚ lam)
    (π : Series →ₐ[ℂ] T) (hπ : ∀ g, π g = 0 → PowerSeries.X ^ N ∣ g)
    (hy : ∀ j, (∑ i, algebraMap ℂ T (z j i) * x i) - algebraMap ℂ T (centre j - 1) =
      π (PowerSeries.expand h hh.ne' (wave (lam j))))
    (points : Set (Fin (a+1) → IsLocalRing.ResidueField T)) (hs : SmallOnCentre M points)
    (ch : SquareForms T a d → H) (cl : Cy →ₗ[ℚ] H)
    (trace : SheetTrace P x z (fun j => centre j - 1) points ch cl)
    (pol β : H) (hpol : pol ∈ LinearMap.range cl)
    (rep : ∃ u v : ℚ, u ≠ 0 ∧ β = u • ch M + v • pol)
    (hN : let s := width ℂ M e
          let D := D_e A a d e
          h * q m s D * l d * R m s d D * ((b + R m s d D).choose b - 1) < N) :
    (0 < q m (width ℂ M e) (D_e A a d e)) ∧
    DominantPencil M P x z (fun j => centre j - 1) ∧ ∃ γ : Cy, cl γ = β := by
  obtain ⟨hq, dom⟩ := finite_test M hm hom P he G pr x hb res hres hl z
    (fun j => centre j - 1) π hπ _ hy (ramified_contact hlam hh _) (by
      apply lt_of_eq_of_lt _ hN
      unfold radicalExponent
      ring)
  obtain ⟨n, hn, sheet, γ, hc, hγ⟩ := trace M hs dom
  simp only [hc, Finset.sum_const, Finset.card_univ, Fintype.card_fin] at hγ
  obtain ⟨δ, hδ⟩ := hpol
  obtain ⟨u, v, _, hβ⟩ := rep
  refine ⟨hq, dom, u • ((n : ℚ)⁻¹ • γ) + v • δ, ?_⟩
  rw [map_add, map_smul, map_smul, map_smul, hγ, hδ, ← Nat.cast_smul_eq_nsmul ℚ,
    inv_smul_smul₀ (by positivity), hβ]

end FiniteJet

/-! ## Corollary 4. Restrict first, then measure the width -/

def hilbertConstant (c : Fin (d+1) → ℚ) := ∑ i, ⌈c i⌉₊

theorem hilbert_bound (c : Fin (d+1) → ℚ) (he : 1 ≤ e) {n : ℕ}
    (h : (n : ℚ) = ∑ i, c i * (e : ℚ) ^ i.val) : n ≤ hilbertConstant c * e^d := by
  unfold hilbertConstant
  rw [Finset.sum_mul]
  apply Nat.cast_le (α := ℚ) |>.mp
  rw [h, Nat.cast_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [Nat.cast_mul, Nat.cast_pow]
  exact mul_le_mul (Nat.le_ceil _)
    (pow_le_pow_right₀ (by exact_mod_cast he) (Nat.le_of_lt_succ i.isLt))
    (by positivity) (by positivity)

section Twist
open IsLocalRing
variable {T Z : Type} [CommRing T] [Algebra ℂ T] [IsLocalRing T]
  [AddCommGroup Z] [Module T Z] [Module.Finite T Z]

abbrev Fibre (T Z : Type) [CommRing T] [IsLocalRing T] [AddCommGroup Z] [Module T Z] :=
  ResidueField T ⊗[T] Z

omit [Algebra ℂ T] in
/-- From central spanning to generators over the thickening, using
Nakayama. Independence upstairs is unnecessary for the estimate. -/
theorem lift_generators {ι : Type} [Fintype ι] (v : ι → Z)
    (hs : Submodule.span (ResidueField T)
      (Set.range (fun i => (1 : ResidueField T) ⊗ₜ[T] v i)) = ⊤) :
    ∃ (κ : Type) (_ : Fintype κ) (j : κ → ι),
      Fintype.card κ = Module.finrank (ResidueField T) (Fibre T Z) ∧
      Submodule.span T (Set.range (v ∘ j)) = ⊤ := by
  obtain ⟨κ, j, hj, hsp, hli⟩ := exists_linearIndependent' (ResidueField T)
    (fun i => (1 : ResidueField T) ⊗ₜ[T] v i)
  let _ := Fintype.ofInjective j hj
  have top := hsp.trans hs
  refine ⟨κ, inferInstance, j, ?_, ?_⟩
  · exact (Module.finrank_eq_card_basis (Module.Basis.mk hli top.ge)).symm
  · rw [← map_tensorProduct_mk_eq_top, Submodule.map_span,
      ← Submodule.restrictScalars_span T (ResidueField T) Ideal.Quotient.mk_surjective,
      Submodule.restrictScalars_eq_top_iff, ← Set.range_comp]
    exact top

omit [IsLocalRing T] [Module.Finite T Z] in
private theorem rewrite_sections {κ : Type} [Fintype κ] (F : κ → Poly (a+1))
    (hF : ∀ t, (F t).IsHomogeneous e)
    (res : MvPolynomial (Fin (a+1)) T →ₗ[T] Z)
    (gen : Submodule.span T (Set.range (fun t => res (map (algebraMap ℂ T) (F t)))) = ⊤)
    (M : SquareForms T a d) :
    ∃ M' : SquareForms T a d, (∀ i j, (M' i j).IsHomogeneous e) ∧
      (∀ i j, res (M' i j) = res (M i j)) ∧ width ℂ M' e ≤ (2*d)^2 * Fintype.card κ := by
  have h (i j : Fin (2*d)) : ∃ c : κ → T,
      ∑ t, c t • res (map (algebraMap ℂ T) (F t)) = res (M i j) :=
    (Submodule.top_le_span_range_iff_forall_exists_fun T).mp gen.ge _
  choose c hc using h
  let M' : SquareForms T a d := Matrix.of fun i j =>
    ∑ t, C (c i j t) * map (algebraMap ℂ T) (F t)
  refine ⟨M', ?_, ?_, ?_⟩
  · exact fun i j => IsHomogeneous.sum _ _ _ fun t _ =>
      ((hF t).map (algebraMap ℂ T)).C_mul _
  · intro i j
    simp only [M', Matrix.of_apply, map_sum, ← smul_eq_C_mul, map_smul, hc]
  · let coeffs (v : Fin (2*d) × Fin (2*d) × κ) := c v.1 v.2.1 v.2.2
    let V := Submodule.span ℂ (Set.range coeffs)
    have : Module.Finite ℂ V := Module.Finite.span_of_finite ℂ (Set.finite_range _)
    refine le_trans (Submodule.finrank_mono (t := V) ?_)
      ((finrank_range_le_card (R := ℂ) coeffs).trans_eq (by simp [sq, mul_assoc]))
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨i, rfl⟩
    simp only [SetLike.mem_coe, entryCoeff, M', Matrix.of_apply, coeff_sum]
    refine Submodule.sum_mem _ fun t _ => ?_
    rw [coeff_C_mul, coeff_map, mul_comm, ← Algebra.smul_def]
    exact V.smul_mem _ (Submodule.subset_span ⟨(i.1, i.2.1, t), rfl⟩)

/-- The constant only uses d and the Hilbert polynomial. The inputs
are generation on the central fibre and its Hilbert formula in the
stable range. The conclusion preserves every entry as a section on X_N. -/
theorem cor_twist (he : 1 ≤ e) (M : SquareForms T a d)
    (res : MvPolynomial (Fin (a+1)) T →ₗ[T] Z)
    (c : Fin (d+1) → ℚ)
    (hilb : (Module.finrank (ResidueField T) (Fibre T Z) : ℚ) =
      ∑ i, c i * (e : ℚ) ^ i.val)
    (gen : Submodule.span (ResidueField T) (Set.range fun t : Sym (Fin (a+1)) e =>
      (1 : ResidueField T) ⊗ₜ[T] res (monomial (Sym.equivNatSum _ e t).val 1)) = ⊤) :
    ∃ M' : SquareForms T a d, (∀ i j, (M' i j).IsHomogeneous e) ∧
      (∀ i j, res (M' i j) = res (M i j)) ∧
      width ℂ M' e ≤ ((2*d)^2 * hilbertConstant c) * e^d := by
  obtain ⟨κ, inst, j, hdim, hspan⟩ := lift_generators (T := T)
    (fun t : Sym (Fin (a+1)) e => res (monomial (Sym.equivNatSum _ e t).val 1)) gen
  let F (i : κ) : Poly (a+1) := monomial (Sym.equivNatSum _ e (j i)).val 1
  have hF (i : κ) : (F i).IsHomogeneous e :=
    isHomogeneous_monomial _ (by
      exact (Sym.equivNatSum _ e (j i)).property)
  obtain ⟨M', hm, hr, hw⟩ := rewrite_sections F hF res
    (by simpa [F, Function.comp_def] using hspan) M
  refine ⟨M', hm, hr, hw.trans ?_⟩
  rw [hdim, mul_assoc]
  exact Nat.mul_le_mul_left _ (hilbert_bound c he hilb)

end Twist

/-! ### Growth of the finite test along a sequence -/

def threshold (m b a d A e s : ℕ) :=
  let D := D_e A a d e
  radicalExponent m s d D * ((b + R m s d D).choose b - 1)

/-- An exponential in the bit budget k for degree and width. Constants
are chosen before e and s. -/
def Controlled (f : ℕ → ℕ → ℕ) : Prop :=
  ∃ C : ℕ, ∀ k : ℕ, 1 ≤ k → ∀ e s : ℕ, e ≤ 2^k → s ≤ k → f e s ≤ 2^(C*k)

namespace Controlled

variable {f g : ℕ → ℕ → ℕ}

theorem const (n : ℕ) : Controlled (fun _ _ => n) :=
  ⟨n, fun _ hk _ _ _ _ => (Nat.lt_two_pow_self (n := n)).le.trans
    (Nat.pow_le_pow_right (by decide) (Nat.le_mul_of_pos_right n hk))⟩

theorem mono (hf : Controlled f) (h : ∀ e s, g e s ≤ f e s) : Controlled g := by
  obtain ⟨C, hc⟩ := hf
  exact ⟨C, fun k hk e s he hs => (h e s).trans (hc k hk e s he hs)⟩

theorem add (hf : Controlled f) (hg : Controlled g) :
    Controlled (fun e s => f e s + g e s) := by
  obtain ⟨C, hc⟩ := hf
  obtain ⟨D, hd⟩ := hg
  refine ⟨C+D+1, fun k hk e s he hs => ?_⟩
  have h₁ := (hc k hk e s he hs).trans
    (Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.mul_le_mul_right k (Nat.le_add_right C D)))
  have h₂ := (hd k hk e s he hs).trans
    (Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.mul_le_mul_right k (Nat.le_add_left D C)))
  refine (Nat.add_le_add h₁ h₂).trans ?_
  rw [← mul_two, ← pow_succ, Nat.succ_mul]
  exact Nat.pow_le_pow_right (by decide) (Nat.add_le_add_left hk _)

theorem mul (hf : Controlled f) (hg : Controlled g) :
    Controlled (fun e s => f e s * g e s) := by
  obtain ⟨C, hc⟩ := hf
  obtain ⟨D, hd⟩ := hg
  refine ⟨C+D, fun k hk e s he hs => ?_⟩
  rw [add_mul, pow_add]
  exact Nat.mul_le_mul (hc k hk e s he hs) (hd k hk e s he hs)

theorem pow (hf : Controlled f) (n : ℕ) : Controlled (fun e s => f e s ^ n) := by
  induction n with
  | zero => simpa using const 1
  | succ n ih => simp only [pow_succ]; exact ih.mul hf

theorem choose (hf : Controlled f) (n : ℕ) : Controlled (fun e s => (f e s).choose n) :=
  (hf.pow n).mono fun _ _ => Nat.choose_le_pow _ _

end Controlled

theorem threshold_controlled (m b a d A : ℕ) : Controlled (threshold m b a d A) := by
  have he : Controlled (fun e _ => e) := ⟨1, fun k _ _ _ h _ => by simpa⟩
  have hs : Controlled (fun _ s => s) :=
    ⟨1, fun k _ _ _ _ h => by simpa using h.trans (Nat.lt_two_pow_self (n := k)).le⟩
  have hl : Controlled (fun _ s => l d ^ s) := by
    refine ⟨l d, fun k _ _ s _ h => ?_⟩
    rw [pow_mul]
    exact (Nat.pow_le_pow_right (by unfold l; omega : 0 < l d) h).trans
      (Nat.pow_le_pow_left (Nat.lt_two_pow_self (n := l d)).le k)
  have hD : Controlled (fun e _ => D_e A a d e) :=
    (Controlled.const (max 1 A)).mul ((Controlled.const 1).add
      ((((Controlled.const (d+1)).mul he).add (Controlled.const a)).choose a))
  have hR : Controlled (fun e s => R m s d (D_e A a d e)) := by
    simp only [SM_A1.R, pow_add]
    exact (hD.pow m).mul ((Controlled.const (l d ^ m)).mul hl)
  have hq : Controlled (fun e s => q m s (D_e A a d e)) :=
    ((((Controlled.const m).add hD).choose m).add hs).mono fun _ _ =>
      Nat.add_le_add_right (Nat.sub_le ..) _
  exact ((hq.mul (Controlled.const (l d))).mul hR).mul
    ((((Controlled.const b).add hR).choose b).mono fun _ _ => Nat.sub_le ..)

theorem threshold_after_twist (m b a d A B : ℕ) (hd : 0 < d) :
    ∃ C : ℕ, ∀ e s : ℕ, 1 ≤ e → s ≤ B*e^d → threshold m b a d A e s ≤ 2^(C*e^d) := by
  obtain ⟨C, hc⟩ := threshold_controlled m b a d A
  refine ⟨C*(B+1), fun e s he hs => ?_⟩
  have h : e ≤ e^d := by
    simpa using Nat.pow_le_pow_right he (show 1 ≤ d from hd)
  have h₁ : e ≤ (B+1)*e^d := h.trans (Nat.le_mul_of_pos_left _ (by omega))
  rw [mul_assoc C]
  exact hc _ (he.trans h₁) e s (h₁.trans (Nat.lt_two_pow_self.le))
    (hs.trans (Nat.mul_le_mul_right _ (Nat.le_succ _)))

open Filter Asymptotics in
/-- Along every sequence of increasing orders with the twist hypothesis,
the *actual* finite test is eventually met. B can be the constant in
`cor_twist`. No compatibility between successive matrices is needed. -/
theorem twist_eventually (m b a d A B : ℕ) (hd : 0 < d) (e s N : ℕ → ℕ)
    (hN : Tendsto N atTop atTop) (he : ∀ᶠ i in atTop, 1 ≤ e i)
    (hs : ∀ᶠ i in atTop, s i ≤ B * e i ^ d)
    (ho : (fun i => (e i : ℝ)) =o[atTop] (fun i => Real.log (N i) ^ (d : ℝ)⁻¹)) :
    ∀ᶠ i in atTop, threshold m b a d A (e i) (s i) < N i := by
  obtain ⟨C, hc⟩ := threshold_after_twist m b a d A B hd
  have hl : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  filter_upwards [hN.eventually (eventually_ge_atTop 1), he, hs,
    ((ho.pow hd).const_mul_left ((C : ℝ)*Real.log 2 + 1)).eventuallyLE] with i hNi hei hsi h
  have hn : (1 : ℝ) ≤ N i := by exact_mod_cast hNi
  have hlog := Real.log_nonneg hn
  rw [Real.rpow_inv_natCast_pow hlog hd.ne', Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_nonneg (by positivity), abs_of_nonneg hlog] at h
  refine (hc _ _ hei hsi).trans_lt ?_
  have hpos : 0 < (e i : ℝ)^d := pow_pos (by exact_mod_cast (show 0 < e i from hei)) _
  apply (Nat.cast_lt (α := ℝ)).mp
  rw [Nat.cast_pow, Nat.cast_ofNat, ← Real.log_lt_log_iff (by positivity) (by linarith),
    Real.log_pow, Nat.cast_mul, Nat.cast_pow]
  nlinarith

/-! ## §5. The cyclic triple cover of a genus-five curve -/

abbrev PrymSpace := Fin 3 → ℚ

/-- Intersection matrix of the three lifts in the order z₀, z₁, z₂. -/
def prymGram : Matrix (Fin 3) (Fin 3) ℚ :=
  !![648, 621, 621; 621, 648, 621; 621, 621, 648]

def prymPair (x y : PrymSpace) : ℚ := x ⬝ᵥ (prymGram *ᵥ y)

def prymA : PrymSpace := ![1, 1, 1]
def thetaFour : PrymSpace := (24 : ℚ) • prymA
def betaP : PrymSpace := ![1, 0, 0] - (1/3 : ℚ) • prymA

def primitiveSquare (z : PrymSpace) : ℚ :=
  prymPair z z - prymPair z thetaFour ^ 2 / prymPair thetaFour thetaFour

/-- All numbers are rational, including the correction along the polarization.
The parameter t can change with the jet while k stays fixed. -/
theorem prym_calculation (k t : ℚ) :
    prymGram.det = 1377810 ∧ prymGram.rank = 3 ∧
    prymGram *ᵥ prymA = (1890 : ℚ) • prymA ∧
    prymPair thetaFour thetaFour = 3265920 ∧
    prymPair betaP thetaFour = 0 ∧ prymPair betaP betaP = 18 ∧
    prymPair betaP (k • betaP + t • thetaFour) = 18*k ∧
    primitiveSquare (k • betaP + t • thetaFour) = 18*k^2 := by
  have hd : prymGram.det = 1377810 := by norm_num [prymGram, Matrix.det_fin_three]
  have hr := prymGram.rank_of_isUnit ((Matrix.isUnit_iff_isUnit_det _).mpr
    (isUnit_iff_ne_zero.mpr (by rw [hd]; norm_num)))
  refine ⟨hd, by simpa using hr, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · funext i
    fin_cases i <;> norm_num [prymGram, prymA, Matrix.mulVec, dotProduct, Fin.sum_univ_succ]
  all_goals
    norm_num [primitiveSquare, prymPair, prymGram, thetaFour, prymA, betaP,
      Matrix.mulVec, dotProduct, Fin.sum_univ_succ] <;> ring

/-- The order is arbitrary. A uniform positive denominator in the virtual
lifts gives the same k in these identities on every thickening. The map
read gives coordinates on the three-dimensional space of lift classes. -/
theorem prym_matrix {K T V H B U : Type} [CommRing K] [CommRing T] [AddCommGroup V]
    [CommRing H] [Algebra ℚ H] (g : BundleData K T V H B U a 8)
    (read : H →ₗ[ℚ] PrymSpace) (β : H) (hβ : read β = betaP)
    (t : ℚ) (ht : read (g.pol ^ 4) = t • thetaFour)
    (Fp Fm : B) (k : ℤ) (hk : 0 < k) (e₀ : ℕ)
    (below : ∀ i < 4, g.ch i (g.cls Fp - g.cls Fm) = 0)
    (lead : g.ch 4 (g.cls Fp - g.cls Fm) = (k : ℚ) • β) :
    ∃ (F : B) (M : Matrix (Fin 16) (Fin 16) (MvPolynomial (Fin (a+1)) K)) (e : ℕ),
      e₀ ≤ e ∧ ImageBundle g F e M ∧ g.rank F = 8 ∧
      prymPair betaP (read (g.ch 4 (g.cls F))) = 18*k ∧
      primitiveSquare (read (g.ch 4 (g.cls F))) = 18*(k : ℚ)^2 := by
  obtain ⟨F, M, e, r, b, u, he, im, hch, _⟩ :=
    lemma_conversion g (by decide : 0 < 4) Fp Fm β k hk.ne' e₀ below lead
  refine ⟨F, M, e, he, im, im.1, ?_⟩
  rw [hch, map_add, map_smul, map_smul, hβ, ht, smul_smul]
  exact (prym_calculation k (correction r (b+u) 4 * t)).2.2.2.2.2.2

/-! ## §7. Split Frobenius, disjoint divisor products and twist interpolation -/

section EllipticAlgebra

variable {K H ι : Type} [Field K] [CommRing H] [Algebra K H] {c : ℕ}

/-- The diagonal with the axes subtracted and its partial Frobenius
pullback separate the two mixed lines. The scalar choices need not be
compatible between different pairs. -/
theorem mixed_lines (W : Submodule K H) (x y : H) (α δ : K) (hne : α ≠ δ)
    (hd : x - y ∈ W) (hf : α • x - δ • y ∈ W) : x ∈ W ∧ y ∈ W := by
  have hx : (α - δ) • x ∈ W := by
    rw [sub_smul, show α • x - δ • x = (α • x - δ • y) - δ • (x-y) by
      rw [smul_sub]; abel]
    exact W.sub_mem hf (W.smul_mem _ hd)
  have h := W.smul_mem (α - δ)⁻¹ hx
  rw [inv_smul_smul₀ (sub_ne_zero.mpr hne)] at h
  exact ⟨h, by simpa using W.sub_mem h hd⟩

/-- Multilinearity allows one independent choice from each disjoint block. -/
theorem product_of_spans (t : Finset ι) (D : ι → Set H) (f : ι → H)
    (hf : ∀ i ∈ t, f i ∈ Submodule.span K (D i))
    (W : Submodule K H) (hw : ∀ g : ι → H, (∀ i ∈ t, g i ∈ D i) → ∏ i ∈ t, g i ∈ W) :
    ∏ i ∈ t, f i ∈ W := by
  induction t using Finset.induction_on generalizing W with
  | empty => exact hw f (by simp)
  | @insert i t hi ih =>
    rw [Finset.prod_insert hi]
    have hi' := hf i (Finset.mem_insert_self ..)
    suffices hh : ∀ x ∈ Submodule.span K (D i), x * ∏ j ∈ t, f j ∈ W from hh _ hi'
    intro a ha
    induction ha using Submodule.span_induction with
    | mem x hx =>
      refine ih (fun j hj => hf j (Finset.mem_insert_of_mem hj))
        (W.comap (LinearMap.mul K H x)) ?_
      intro g hg
      have hh := hw (Function.update g i x) (by
        intro j hj
        rcases Finset.mem_insert.mp hj with rfl | hj
        · simpa using hx
        rw [Function.update_of_ne (show j ≠ i from fun he => hi (he ▸ hj))]
        exact hg j hj)
      rw [Finset.prod_insert hi, Function.update_self, Finset.prod_congr
        (s₂ := t) (g := g) rfl (fun j hj => Function.update_of_ne
          (show j ≠ i from fun he => hi (he ▸ hj)) _ _)] at hh
      exact hh
    | zero => simp
    | add x y _ _ hx hy => rw [add_mul]; exact W.add_mem hx hy
    | smul a x _ hx => rw [smul_mul_assoc]; exact W.smul_mem a hx

private theorem square_zero_binomial (x y : H) (hy : y^2 = 0) (n : ℕ) :
    (x+y)^(n+1) = x^(n+1) + (n+1 : H)*x^n*y := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ _ (n+1), ih, Nat.cast_succ]
    linear_combination (n+1 : H) * x^n * hy

/-- A point, a diagonal and a pullback of either have square zero.
For this class of divisors polarization needs just one tensor product. -/
theorem divisor_power (t : Finset ι) (f : ι → H) (hsq : ∀ i ∈ t, f i ^ 2 = 0) :
    (∑ i ∈ t, f i)^t.card = (t.card.factorial : H) * ∏ i ∈ t, f i ∧
    (∑ i ∈ t, f i)^(t.card+1) = 0 := by
  induction t using Finset.induction_on with
  | empty => simp
  | @insert i t hi ih =>
    obtain ⟨h, hz⟩ := ih (fun j hj => hsq j (Finset.mem_insert_of_mem hj))
    have h2 := hsq i (Finset.mem_insert_self ..)
    rw [Finset.sum_insert hi, add_comm (f i), Finset.prod_insert hi,
      Finset.card_insert_of_notMem hi, square_zero_binomial _ _ h2,
      square_zero_binomial _ _ h2 (t.card+1), pow_succ _ (t.card+1), hz, h,
      Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ]
    constructor <;> ring

/-- Vector-valued interpolation: extract the constant term from c+1
distinct twists. The ambient vector space need not have a chosen basis. -/
theorem interpolate_twists (W : Submodule K H) (t : Fin (c+1) → K)
    (ht : Function.Injective t) (v : Fin (c+1) → H)
    (hs : ∀ i, (∑ j, t i ^ j.val • v j) ∈ W) : v 0 ∈ W := by
  let V := Matrix.vandermonde t
  have hv : V⁻¹ * V = 1 :=
    Matrix.nonsing_inv_mul V (isUnit_iff_ne_zero.mpr (Matrix.det_vandermonde_ne_zero_iff.mpr ht))
  have he : ∑ i, V⁻¹ 0 i • (∑ j, t i ^ j.val • v j) = v 0 := by
    simp_rw [Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    have h (j : Fin (c+1)) : ∑ i, V⁻¹ 0 i * t i ^ j.val = if (0 : Fin (c+1)) = j then 1 else 0 := by
      simpa only [Matrix.mul_apply, Matrix.one_apply, V, Matrix.vandermonde_apply] using
        congrArg (fun M : Matrix (Fin (c+1)) (Fin (c+1)) K => M 0 j) hv
    simp_rw [← Finset.sum_smul, h]
    simp
  rw [← he]
  exact W.sum_mem fun i _ => W.smul_mem _ (hs i)

/-- The weights after the Tate twist are powers of the ratio of the
two Frobenius eigenvalues. Nonzero weights cannot be periodic. -/
theorem balanced_of_periodic [Fintype ι] (F : H →ₗ[K] H)
    (ρ : K) (ord : ∀ z : ℤ, z ≠ 0 → ρ^z ≠ 1)
    (w : ι → ℤ) (v : ι → H) (hv : LinearIndependent K v)
    (eig : ∀ i, F (v i) = ρ ^ w i • v i)
    (u : ι → K) {n : ℕ} (hn : 0 < n)
    (per : (F ^ n) (∑ i, u i • v i) = ∑ i, u i • v i) :
    ∀ i, u i ≠ 0 → w i = 0 := by
  have it (i : ι) (k : ℕ) : (F^k) (v i) = (ρ ^ w i)^k • v i := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', Module.End.mul_apply, ih, map_smul, eig, smul_smul, pow_succ]
  have hs : ∑ i, (u i * (ρ ^ w i)^n - u i) • v i = 0 := by
    simp only [map_sum, map_smul, it, smul_smul] at per
    simp only [sub_smul, Finset.sum_sub_distrib, sub_eq_zero.mpr per]
  intro i hi
  have he := sub_eq_zero.mp (Fintype.linearIndependent_iff.mp hv _ hs i)
  by_contra hw
  have hpow : (ρ ^ w i)^n = 1 := mul_left_cancel₀ hi (he.trans (mul_one _).symm)
  apply ord (w i * (n : ℤ)) (mul_ne_zero hw (by positivity))
  rw [zpow_mul, zpow_natCast, hpow]

end EllipticAlgebra


section EllipticScale

variable {K L H : Type} [Field K] [Field L] [CommRing H] [Algebra K H]
variable {c p S : ℕ}

/-- In §7 the support is charged separately for each entry, even when
the same Segre monomial occurs in several entries. -/
def occurrences (M : SquareForms L a m) : ℕ := ∑ i, ∑ j, (M i j).support.card

def matrixCost (M : SquareForms L a m) (e : ℕ) : ℝ :=
  (occurrences M : ℝ) * Real.log ((e : ℝ) + 2)

/-- Coordinates of a reduction. L is the geometric coefficient field of
the matrices. K is the coefficient field of split cohomology. F acts on
the Tate-twisted degree under consideration. -/
structure Reduction (K L H : Type) [Field K] [Field L] [CommRing H] [Algebra K H]
    (a m : ℕ) where
  points : Set (Fin (a+1) → L)
  cutoff : ℕ
  character : ℕ → SquareForms L a m → H
  part : Submodule K H
  F : H →ₗ[K] H

variable (E : Reduction K L H a m)

def Admissible (e : ℕ) (M : SquareForms L a m) : Prop :=
  E.cutoff ≤ e ∧ (∀ i j, (M i j).IsHomogeneous e) ∧
    ∀ x ∈ E.points, (M.map (eval x)).rank = m

def Periodic (x : H) : Prop := x ∈ E.part ∧ ∃ n : ℕ, 0 < n ∧ (E.F ^ n) x = x

def Tate : Submodule K H := Submodule.span K {x | Periodic E x}

def W (B : ℝ) : Submodule K H :=
  Submodule.span K {x | ∃ e M, Admissible E e M ∧ matrixCost M e ≤ B ∧ E.character e M = x}

def boundedSpan (p S D : ℕ) : Submodule K H :=
  Submodule.span K {x | ∃ e M, Admissible E e M ∧ occurrences M ≤ S ∧ e ≤ D*p ∧
    E.character e M = x}

/-- The span of periodic vectors is the periodic subspace: use a common
multiple of the two periods when adding vectors. -/
theorem mem_tate_iff (x : H) : x ∈ Tate E ↔ Periodic E x := by
  refine ⟨fun h => ?_, fun h => Submodule.subset_span h⟩
  have multiple (y : H) (n : ℕ) (hy : (E.F^n) y = y) (k : ℕ) : (E.F^(n*k)) y = y := by
    rw [pow_mul]
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ, Module.End.mul_apply, hy, ih]
  induction h using Submodule.span_induction with
  | mem _ hx => exact hx
  | zero => exact ⟨E.part.zero_mem, 1, one_pos, map_zero _⟩
  | add x y _ _ hx hy =>
    obtain ⟨hx, i, hi, hix⟩ := hx
    obtain ⟨hy, j, hj, hjy⟩ := hy
    exact ⟨E.part.add_mem hx hy, i*j, Nat.mul_pos hi hj, by
      rw [map_add, multiple x i hix j, Nat.mul_comm, multiple y j hjy i]⟩
  | smul a x _ hx =>
    obtain ⟨hx, i, hi, hix⟩ := hx
    exact ⟨E.part.smul_mem a hx, i, hi, by rw [map_smul, hix]⟩

/-- The common list of monomials surviving stacking and constant row and
column combinations. There can be repetitions and cancellations. -/
def FromMonomials (M : SquareForms L a m) (e S : ℕ) : Prop :=
  ∃ (v : Fin S → Fin (a+1) →₀ ℕ) (u : Fin (2*m) → Fin (2*m) → Fin S → L),
    (∀ t, (v t).degree = e) ∧ ∀ i j, M i j = ∑ t, monomial (v t) (u i j t)

theorem support_count (M : SquareForms L a m) (hm : FromMonomials M e S) :
    (∀ i j, (M i j).IsHomogeneous e) ∧ occurrences M ≤ (2*m)^2 * S := by
  obtain ⟨v, u, hd, h⟩ := hm
  constructor
  · intro i j
    rw [h]
    exact IsHomogeneous.sum _ _ _ fun t _ => isHomogeneous_monomial _ (hd t)
  have ht (i j : Fin (2*m)) : (M i j).support.card ≤ S := by
    rw [h]
    refine le_trans (Finset.card_le_card (t := Finset.univ.image v) ?_)
      (Finset.card_image_le.trans_eq (by simp))
    intro w hw
    obtain ⟨t, ht, hw⟩ := Finset.mem_biUnion.mp (support_sum hw)
    exact Finset.mem_image.mpr ⟨t, ht, (Finset.mem_singleton.mp
      (support_monomial_subset hw)).symm⟩
  unfold occurrences
  calc
    _ ≤ ∑ _i : Fin (2*m), ∑ _j : Fin (2*m), S :=
      Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ht i j
    _ = _ := by simp [sq, mul_assoc]

def upperConstant (S : ℕ) : ℝ := 2*(S : ℝ)+1

theorem logarithmic_budget (hp : D+2 ≤ p) (M : SquareForms L a m)
    (hs : occurrences M ≤ S) (he : e ≤ D*p) :
    matrixCost M e ≤ upperConstant S * Real.log p := by
  have hp' : (1 : ℝ) ≤ p := by exact_mod_cast (show 1 ≤ p by omega)
  have h : (e : ℝ) + 2 ≤ (p : ℝ)^2 := by
    exact_mod_cast (show e+2 ≤ p^2 by nlinarith)
  have hlog := Real.log_le_log (by positivity) h
  rw [Real.log_pow] at hlog
  have hs' : (occurrences M : ℝ) ≤ S := by exact_mod_cast hs
  refine (mul_le_mul hs' hlog (Real.log_nonneg (by linarith))
    (by positivity)).trans ?_
  norm_num [upperConstant]
  nlinarith [Real.log_nonneg hp']

/-- A point or one of the two elementary mixed tensors. For the latter
the two graph differences belong to the divisor span of this block. -/
def Block (K : Type) [Field K] [Algebra K H] (D : Set H) (z : H) : Prop :=
  z ∈ D ∨ ∃ (x y : H) (α δ : K), α ≠ δ ∧ (z = x ∨ z = y) ∧
    x - y ∈ Submodule.span K D ∧ α • x - δ • y ∈ Submodule.span K D

theorem block_mem {U : Set H} {x : H} (hx : Block K U x) :
    x ∈ Submodule.span K U := by
  rcases hx with h | ⟨u, v, α, δ, hne, h, hd, hf⟩
  · exact Submodule.subset_span h
  have hm := mixed_lines _ _ _ _ _ hne hd hf
  rcases h with rfl | rfl
  · exact hm.1
  · exact hm.2

/-- The geometric spread input for *one line bundle*. Twist coefficients,
the dictionary of Segre monomials, the matrix and its target degree may
all vary. Bounds on the list size and on the initial degree are uniform.
No untwisted realization or statement about spans is assumed. -/
def TwistSamples (c p S D : ℕ) (x : H) : Prop :=
  ∃ (t : Fin (c+1) → K) (v : Fin (c+1) → H), Function.Injective t ∧
    v 0 = x ∧ ∀ i, ∃ (a' : ℕ) (M : SquareForms L a m),
      a' ≤ D ∧ E.cutoff ≤ a'*p ∧ FromMonomials M (a'*p) S ∧
      (∀ y ∈ E.points, (M.map (eval y)).rank = m) ∧
      E.character (a'*p) M = ∑ j, t i ^ j.val • v j

theorem untwist {x : H} (hs : TwistSamples E c p S D x) :
    x ∈ boundedSpan E p ((2*m)^2*S) D := by
  obtain ⟨t, v, ht, rfl, h⟩ := hs
  refine interpolate_twists _ t ht v ?_
  intro i
  obtain ⟨r, M, hr, he, hm, hpt, hc⟩ := h i
  obtain ⟨hom, hocc⟩ := support_count M hm
  exact Submodule.subset_span ⟨r*p, M, ⟨he, hom, hpt⟩, hocc, Nat.mul_le_mul_right p hr, hc⟩

/-- Künneth and spread data after splitting Frobenius. A balanced basis
tensor is grouped into disjoint blocks. D i contains point or graph
divisors (including the axes); each squares to zero. The last field is
for the line bundles obtained by tensoring one choice in each block. -/
structure OrdinaryModel (c p S D : ℕ) where
  ι : Type
  finite : Fintype ι
  ratio : K
  ordinary : ∀ n : ℤ, n ≠ 0 → ratio ^ n ≠ 1
  weight : ι → ℤ
  tensor : ι → H
  independent : LinearIndependent K tensor
  complete : E.part ≤ Submodule.span K (Set.range tensor)
  eigen : ∀ i, E.F (tensor i) = ratio ^ weight i • tensor i
  algebraic : ∀ e M, Admissible E e M → Periodic E (E.character e M)
  blocks : ∀ i, weight i = 0 →
    ∃ (U : Fin c → Set H) (f : Fin c → H), tensor i = ∏ j, f j ∧
      (∀ j, Block K (U j) (f j)) ∧ (∀ j, ∀ x ∈ U j, x^2 = 0) ∧
      ∀ g : Fin c → H, (∀ j, g j ∈ U j) →
        TwistSamples E c p S D ((c.factorial : K)⁻¹ • (∑ j, g j)^c)

variable [CharZero K]

theorem balanced_tensor (G : OrdinaryModel E c p S D) (i : G.ι) (hw : G.weight i = 0) :
    G.tensor i ∈ boundedSpan E p ((2*m)^2*S) D := by
  obtain ⟨U, f, hf, hb, hs, hL⟩ := G.blocks i hw
  rw [hf]
  refine product_of_spans Finset.univ U f (fun j _ => block_mem (hb j)) _ ?_
  intro g hg
  have h := untwist E (hL g (fun j => hg j (Finset.mem_univ _)))
  have hpow := (divisor_power Finset.univ g (fun j hj => hs j _ (hg j hj))).1
  rw [Finset.card_univ, Fintype.card_fin] at hpow
  have hsmul : (∑ j, g j)^c = (c.factorial : K) • ∏ j, g j := by
    rw [hpow, Algebra.smul_def, map_natCast]
  rwa [hsmul, inv_smul_smul₀ (Nat.cast_ne_zero.mpr (Nat.factorial_pos c).ne')] at h

/-- The upper assertion of Theorem 7. The same explicit constant works at
every good ordinary prime with these spread bounds. The second equality
records the bounded-support, linear-degree strengthening separately. -/
theorem theorem_ell_split (G : OrdinaryModel E c p S D) (hp : D+2 ≤ p) :
    0 < upperConstant ((2*m)^2*S) ∧
    W E (upperConstant ((2*m)^2*S) * Real.log p) = Tate E ∧
    boundedSpan E p ((2*m)^2*S) D = Tate E := by
  let _ := G.finite
  let B := upperConstant ((2*m)^2*S) * Real.log p
  have h₁ : boundedSpan E p ((2*m)^2*S) D ≤ W E B := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨e, M, ha, hs, he, rfl⟩
    exact Submodule.subset_span ⟨e, M, ha, logarithmic_budget hp M hs he, rfl⟩
  have h₂ : W E B ≤ Tate E := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨e, M, ha, _, rfl⟩
    exact (mem_tate_iff E _).mpr (G.algebraic e M ha)
  have h₃ : Tate E ≤ boundedSpan E p ((2*m)^2*S) D := by
    intro x hx
    obtain ⟨hpart, n, hn, he⟩ := (mem_tate_iff E x).mp hx
    obtain ⟨u, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun K).mp (G.complete hpart)
    have hw := balanced_of_periodic E.F G.ratio G.ordinary G.weight G.tensor
      G.independent G.eigen u hn he
    refine Submodule.sum_mem _ fun i _ => ?_
    by_cases hi : u i = 0
    · simp [hi]
    exact Submodule.smul_mem _ _ (balanced_tensor E G i (hw i hi))
  exact ⟨by unfold upperConstant; positivity, le_antisymm h₂ (h₃.trans h₁),
    le_antisymm (h₁.trans h₂) h₃⟩

end EllipticScale

/-! ### Descent from the splitting field -/

section Descent

variable {k K L V H : Type} [Field k] [Field K] [Algebra k K]
  [CommRing V] [Algebra k V] [CommRing H] [Algebra k H] [Algebra K H]
  [IsScalarTower k K H] [Field L] {p c S : ℕ}

/-- Detect non-membership by a functional on the quotient and extend it
to K. Only the comparison on the entire ambient space is required. -/
theorem descend_span (i : V →ₗ[k] H) (hi : Function.Bijective (i.liftBaseChange K))
    (U : Submodule k V) (x : V) (hx : i x ∈ Submodule.span K (i '' (U : Set V))) :
    x ∈ U := by
  by_contra hn
  have hq : U.mkQ x ≠ 0 := fun h => hn ((Submodule.Quotient.mk_eq_zero U).mp h)
  obtain ⟨f, hf⟩ := Module.Projective.exists_dual_eq_one k hq
  let j := LinearEquiv.ofBijective (i.liftBaseChange K) hi
  let g := ((Algebra.linearMap k K).comp (f.comp U.mkQ)).liftBaseChange K
  let φ := g.comp j.symm.toLinearMap
  have he (y : V) : φ (i y) = algebraMap k K (f (U.mkQ y)) := by
    have hy : j (1 ⊗ₜ[k] y) = i y := LinearMap.liftBaseChange_one_tmul _ _ _
    change g (j.symm (i y)) = _
    rw [← hy, j.symm_apply_apply]
    exact LinearMap.liftBaseChange_one_tmul _ _ _
  have hker : Submodule.span K (i '' (U : Set V)) ≤ LinearMap.ker φ := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨y, hy, rfl⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker, he, show U.mkQ y = 0 from
      (Submodule.Quotient.mk_eq_zero U).mpr hy, map_zero, map_zero]
  have hz := LinearMap.mem_ker.mp (hker hx)
  rw [he, hf, map_one] at hz
  exact one_ne_zero hz

/-- Theorem 7 over the original coefficient field k (in the paper ℚ_ℓ).
The comparison identifies the graded part, commutes with twisted
Frobenius, and sends each matrix character to the split one. -/
theorem theorem_ell [CharZero K] (E₀ : Reduction k L V a m) (E : Reduction K L H a m)
    (G : OrdinaryModel E c p S D) (hp : D+2 ≤ p)
    (i : V →ₗ[k] H) (hi : Function.Bijective (i.liftBaseChange K))
    (hpart : ∀ x, x ∈ E₀.part ↔ i x ∈ E.part)
    (hF : ∀ x, i (E₀.F x) = E.F (i x))
    (hX : E₀.points = E.points) (he : E₀.cutoff = E.cutoff)
    (hc : ∀ e M, i (E₀.character e M) = E.character e M) :
    0 < upperConstant ((2*m)^2*S) ∧
    W E₀ (upperConstant ((2*m)^2*S) * Real.log p) = Tate E₀ ∧
    boundedSpan E₀ p ((2*m)^2*S) D = Tate E₀ := by
  let B := upperConstant ((2*m)^2*S) * Real.log p
  obtain ⟨hA, _, hsp⟩ := theorem_ell_split E G hp
  have hadm (e : ℕ) (M : SquareForms L a m) : Admissible E₀ e M ↔ Admissible E e M := by
    rw [Admissible, Admissible, hX, he]
  have inj : Function.Injective i := by
    intro x y hxy
    apply sub_eq_zero.mp
    suffices x-y ∈ (⊥ : Submodule k V) from this
    apply descend_span i hi
    rw [map_sub, hxy, sub_self]
    exact Submodule.zero_mem _
  have hper (x : V) : Periodic E₀ x ↔ Periodic E (i x) := by
    have iter (n : ℕ) : i ((E₀.F^n) x) = (E.F^n) (i x) := by
      induction n with
      | zero => simp
      | succ n ih => rw [pow_succ', pow_succ', Module.End.mul_apply,
          Module.End.mul_apply, hF, ih]
    simp only [Periodic, hpart, ← iter, inj.eq_iff]
  let U := boundedSpan E₀ p ((2*m)^2*S) D
  have h₁ : U ≤ W E₀ B := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨e, M, ha, hs, hd, rfl⟩
    exact Submodule.subset_span ⟨e, M, ha, logarithmic_budget hp M hs hd, rfl⟩
  have h₂ : W E₀ B ≤ Tate E₀ := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨e, M, ha, _, rfl⟩
    rw [SetLike.mem_coe, mem_tate_iff, hper, hc]
    exact G.algebraic e M ((hadm _ _).mp ha)
  have h₃ : Tate E₀ ≤ U := by
    have incl : boundedSpan E p ((2*m)^2*S) D ≤ Submodule.span K (i '' (U : Set V)) := by
      refine Submodule.span_le.mpr ?_
      rintro _ ⟨e, M, ha, hs, hd, rfl⟩
      exact Submodule.subset_span ⟨E₀.character e M,
        Submodule.subset_span ⟨e, M, (hadm _ _).mpr ha, hs, hd, rfl⟩, hc _ _⟩
    intro x hx
    apply descend_span i hi U x
    apply incl
    rw [hsp, mem_tate_iff, ← hper, ← mem_tate_iff]
    exact hx
  exact ⟨hA, le_antisymm h₂ (h₃.trans h₁), le_antisymm (h₁.trans h₂) h₃⟩

end Descent

/-! ### The other scale: the dyadic exceptional set

The arithmetic specialization theorem is a separate input. The system
count and logarithmic masses are recorded separately. The small constant
and the exponent 1/2 below do not depend on the dyadic interval.
-/

section LowCost

variable {K Q : Type} [Field K] [AddCommGroup Q] [Module K Q]
  {L H : ℕ → Type} [∀ p, Field (L p)] [∀ p, CommRing (H p)] [∀ p, Algebra K (H p)]

private theorem log_union (t : Finset ℕ) {ι : Type} [Fintype ι] (f : ι → Finset ℕ)
    (hs : t ⊆ Finset.univ.biUnion f) :
    ∑ p ∈ t, Real.log p ≤ ∑ i, ∑ p ∈ f i, Real.log p := by
  have hn (p : ℕ) : 0 ≤ Real.log p := by
    rcases p with _ | p
    · simp
    exact Real.log_nonneg (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Nat.succ_ne_zero p))
  refine (Finset.sum_le_sum_of_subset_of_nonneg hs (fun p _ _ => hn p)).trans ?_
  generalize (Finset.univ : Finset ι) = u
  induction u using Finset.induction_on with
  | empty => simp
  | insert i u hi ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert hi]
    refine le_trans ?_ (add_le_add_right ih _)
    rw [← Finset.sum_union_inter]
    exact le_add_of_nonneg_right (Finset.sum_nonneg fun p _ => hn p)

/-- A cover by integral support systems. The first bound counts systems,
the second comes from arithmetic cutting for one system. The map sp
is specialization from the old space, independent of the valuation. -/
def ArithmeticCover (E : ∀ p, Reduction K (L p) (H p) a m)
    (sp : ∀ p, Q →ₗ[K] H p) (good : ℕ → Prop) (C B : ℝ) : Prop :=
  ∃ (n : ℕ) (bad : Fin n → Finset ℕ),
    (n : ℝ) ≤ Real.exp (C*B) ∧
    (∀ i, ∑ p ∈ bad i, Real.log p ≤ Real.exp (C*B)) ∧
    ∀ p, good p → ∀ e M, Admissible (E p) e M → matrixCost M e ≤ B →
      ∃ i, p ∉ bad i → ∃ x, sp p x = (E p).character e M

/-- With the arithmetic cover and the spreading of fixed old generators,
one may take A₁ = 1/(8C) and η = 1/2. -/
theorem theorem_ell_low (E : ∀ p, Reduction K (L p) (H p) a m)
    (sp : ∀ p, Q →ₗ[K] H p) (good : ℕ → Prop) {C B₀ : ℝ} (hC : 0 < C)
    (cover : ∀ B ≥ 0, ArithmeticCover E sp good C B)
    (spread : ∀ p, good p → LinearMap.range (sp p) ≤ W (E p) B₀)
    {P : ℕ} (hP : 2 ≤ P) (hB : B₀ ≤ 1/(8*C) * Real.log P) :
    ∃ t : Finset ℕ, (t.card : ℝ) ≤ Real.sqrt P / Real.log P ∧
      ∀ p, P ≤ p → p ≤ 2*P → good p → p ∉ t →
        W (E p) (1/(8*C) * Real.log p) = LinearMap.range (sp p) := by
  let A₁ := 1/(8*C)
  let B := (2*A₁) * Real.log P
  have hPr : (2 : ℝ) ≤ P := by exact_mod_cast hP
  have hP' : 0 < (P : ℝ) := by linarith
  have hl : 0 < Real.log P := Real.log_pos (by linarith)
  have ha : 0 < A₁ := by unfold A₁; positivity
  obtain ⟨n, bad, hn, hbad, lift⟩ := cover B (by unfold B; positivity)
  let t := (Finset.univ.biUnion bad).filter (fun p => P ≤ p ∧ p ≤ 2*P)
  refine ⟨t, (le_div_iff₀ hl).mpr ?_, ?_⟩
  · calc
      (t.card : ℝ) * Real.log P = ∑ _p ∈ t, Real.log P := by simp
      _ ≤ ∑ p ∈ t, Real.log p := Finset.sum_le_sum fun p hp =>
        Real.log_le_log hP' (Nat.cast_le.mpr (Finset.mem_filter.mp hp).2.1)
      _ ≤ ∑ i, ∑ p ∈ bad i, Real.log p := log_union t bad (Finset.filter_subset ..)
      _ ≤ ∑ _i : Fin n, Real.exp (C*B) := Finset.sum_le_sum fun i _ => hbad i
      _ = (n : ℝ) * Real.exp (C*B) := by simp
      _ ≤ Real.exp (C*B) * Real.exp (C*B) :=
        mul_le_mul_of_nonneg_right hn (Real.exp_pos _).le
      _ = Real.sqrt P := by
        rw [← Real.exp_add, Real.sqrt_eq_rpow,
          Real.rpow_def_of_pos hP']
        congr 1
        unfold B A₁
        field_simp
        ring
  · intro p hlo hhi hg ht
    have low := Real.log_le_log hP' (Nat.cast_le.mpr hlo : (P : ℝ) ≤ p)
    have high : Real.log p ≤ 2 * Real.log P := by
      rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, ← Real.log_pow]
      apply Real.log_le_log (by exact_mod_cast (show 0 < p by omega))
      exact_mod_cast (show p ≤ P^2 by nlinarith)
    apply le_antisymm
    · refine Submodule.span_le.mpr ?_
      rintro _ ⟨e, M, had, hcost, rfl⟩
      have hc : matrixCost M e ≤ B := by
        refine hcost.trans ((mul_le_mul_of_nonneg_left high ha.le).trans_eq ?_)
        unfold B
        ring
      obtain ⟨i, hi⟩ := lift p hg e M had hc
      exact hi (fun h => ht (Finset.mem_filter.mpr
        ⟨Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, h⟩, hlo, hhi⟩))
    · apply (spread p hg).trans
      apply Submodule.span_mono
      rintro _ ⟨e, M, had, hcost, rfl⟩
      exact ⟨e, M, had, hcost.trans (hB.trans (mul_le_mul_of_nonneg_left low ha.le)), rfl⟩

end LowCost

end Proofs.SparseCycleMatrices.SM_A2
