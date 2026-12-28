import Proofs.Shared.SH_G3_ProjectionParam
import Proofs.ArithSpecRanks.AS_A1_IntegralProjection
import Proofs.ArithSpecRanks.AS_A2_MahlerHeightBezout
import Mathlib.Algebra.Module.Submodule.Union
import Mathlib.RingTheory.Ideal.MinimalPrime.Noetherian
import Mathlib.RingTheory.Localization.Ideal
import Mathlib.RingTheory.Spectrum.Prime.Topology
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.RingTheory.KrullDimension.Polynomial
import Mathlib.RingTheory.KrullDimension.Field
import Mathlib.RingTheory.MvPolynomial.Basic
import Mathlib.LinearAlgebra.Matrix.Adjugate

/-!
# Paper J, §§1–3. Image bundles and the two degree bounds

The geometric inputs are separated from the algebra. In §2 these are the
bundle operations, central character laws and generation/lifting statements.
In §3 the inputs are a base-change presentation of the ideal sheaf, proper
projection of the small-minor locus, Chow-form divisibilities for a proper
cut and the algebraic Bézout theorem of Kollár. The graph dimension and
Hilbert bound, selection of the cuts, power containment and localization
are proved below.
-/

noncomputable section
open MvPolynomial Proofs.Shared.SH_G3
open scoped Classical Matrix

namespace Proofs.SparseCycleMatrices.SM_A1

set_option maxHeartbeats 800000

variable {m s a d e c r D A : ℕ}

/-! ## The central character calculation -/

section Conversion

variable {K R V H B U : Type*} [CommRing K] [CommRing R] [AddCommGroup V]
  [CommRing H] [Algebra ℚ H]

abbrev SquareForms (K : Type*) [CommRing K] (a d : ℕ) :=
  Matrix (Fin (2*d)) (Fin (2*d)) (MvPolynomial (Fin (a+1)) K)

abbrev Sections (R : Type*) (d : ℕ) := Fin d → R

/-- Local expressions for two bundle maps. The tags in the presentation
below specify which expressions come from global maps of the given bundle. -/
abbrev OnCharts (U R : Type*) [CommRing R] (n k : ℕ) :=
  U → Sections R n →ₗ[R] Sections R k

def correction (r b c : ℕ) : ℚ := (r : ℚ) * (b : ℚ)^c / c.factorial

/-- Geometric operations used in §2. The bundle group V can be K₀ on the
thickening or on an open neighbourhood. U indexes trivializing charts.
The two maps are chosen separately, before lifting their composite. -/
structure BundleData (K R V H B U : Type*) [CommRing K] [CommRing R] [AddCommGroup V]
    [CommRing H] [Algebra ℚ H] (a d : ℕ) where
  cls : B → V
  rank : B → ℕ
  generated : B → Prop
  line : ℕ → V
  twist : ℕ → V →+ V
  ch : ℕ → V →+ H
  pol : H
  chLine : ∀ b i, ch i (line b) = ((b : ℚ)^i / i.factorial) • pol^i
  chTwist : ∀ v b i, ch i (twist b v) =
    ∑ j ∈ Finset.range (i+1), ch j v * ch (i-j) (line b)
  twistLine : ∀ b t, twist t (line b) = line (b+t)
  complement : ∀ F, ∃ (Q : B) (b r : ℕ), cls F + cls Q = r • line b
  generate : ∀ F Q, ∃ (G : B) (t : ℕ), generated G ∧ cls G = twist t (cls F + cls Q)
  adjust : ∀ G, generated G → ∃ (F : B) (i j : ℕ),
    generated F ∧ rank F = d ∧ cls F + i • line 0 = cls G + j • line 0
  covers : B → OnCharts U R (2*d) d → Prop
  embeds : B → ℕ → OnCharts U R d (2*d) → Prop
  chooseSections : ∀ F, generated F → rank F = d →
    ∃ p, covers F p ∧ ∀ u, Function.Surjective (p u)
  dualSections : ∀ F, rank F = d → ∀ e₀, ∃ e ≥ e₀, ∃ j, embeds F e j ∧
    ∀ u, ∃ l : Sections R (2*d) →ₗ[R] Sections R d, l.comp (j u) = LinearMap.id
  realize : ℕ → SquareForms K a d → OnCharts U R (2*d) (2*d)
  lift : ∀ F e p j, covers F p → embeds F e j →
    ∃ M, (∀ i k, (M i k).IsHomogeneous e) ∧
      ∀ u, realize e M u = (j u).comp (p u)

/-- A polynomial matrix with a locally split image identified with F.
The range equality is over the chart ring, which can have nilpotents. -/
def ImageBundle (g : BundleData K R V H B U a d) (F : B) (e : ℕ)
    (M : SquareForms K a d) : Prop :=
  g.rank F = d ∧ (∀ i k, (M i k).IsHomogeneous e) ∧
  ∃ j, g.embeds F e j ∧ ∀ u,
    (∃ l : Sections R (2*d) →ₗ[R] Sections R d, l.comp (j u) = LinearMap.id) ∧
    LinearMap.range (g.realize e M u) = LinearMap.range (j u)

theorem twist_leading (g : BundleData K R V H B U a d) (v : V)
    (h : ∀ i < c, g.ch i v = 0) (t : ℕ) : g.ch c (g.twist t v) = g.ch c v := by
  rw [g.chTwist, Finset.sum_range_succ, Finset.sum_eq_zero]
  · simp [g.chLine]
  · intro j hj
    rw [h j (Finset.mem_range.mp hj), zero_mul]

/-- §2. The difference presentation and the central Chern character are
inputs. The quotient, twists, stabilization, matrix and rational scalars
are outputs. The cutoff for lifting polynomial entries is arbitrary. -/
theorem lemma_conversion (g : BundleData K R V H B U a d) (hc : 0 < c)
    (Fp Fm : B) (β : H) (k : ℤ) (hk : k ≠ 0) (e₀ : ℕ)
    (below : ∀ i < c, g.ch i (g.cls Fp - g.cls Fm) = 0)
    (lead : g.ch c (g.cls Fp - g.cls Fm) = (k : ℚ) • β) :
    ∃ (F : B) (M : SquareForms K a d) (e r b t : ℕ), e₀ ≤ e ∧ ImageBundle g F e M ∧
      g.ch c (g.cls F) = (k : ℚ) • β + correction r (b+t) c • g.pol^c ∧
      ∃ u v : ℚ, u ≠ 0 ∧ β = u • g.ch c (g.cls F) + v • g.pol^c := by
  obtain ⟨Q, b, r, hQ⟩ := g.complement Fm
  obtain ⟨G, t, gen, hG⟩ := g.generate Fp Q
  obtain ⟨F, i, j, genF, rk, hF⟩ := g.adjust G gen
  obtain ⟨p, hp, surj⟩ := g.chooseSections F genF rk
  obtain ⟨e, he, ι, hι, split⟩ := g.dualSections F rk e₀
  obtain ⟨M, hom, hm⟩ := g.lift F e p ι hp hι
  have him : ImageBundle g F e M := by
    refine ⟨rk, hom, ι, hι, fun u => ⟨split u, ?_⟩⟩
    rw [hm, LinearMap.range_comp_of_range_eq_top _ (LinearMap.range_eq_top.mpr (surj u))]
  have hz : g.ch c (g.line 0) = 0 := by simp [g.chLine, zero_pow hc.ne']
  have hs := congrArg (g.ch c) hF
  simp only [map_add, map_nsmul, hz, smul_zero, add_zero] at hs
  have hv : g.cls Fp + g.cls Q = (g.cls Fp - g.cls Fm) + r • g.line b := by
    rw [← hQ, ← add_assoc, sub_add_cancel]
  have hf : g.ch c (g.cls F) = (k : ℚ) • β + correction r (b+t) c • g.pol^c := by
    rw [hs, hG, hv, map_add, map_nsmul, g.twistLine, map_add, map_nsmul,
      twist_leading g _ below, lead, g.chLine, correction, mul_div_assoc,
      mul_smul, Nat.cast_smul_eq_nsmul]
  have hq : (k : ℚ) ≠ 0 := by exact_mod_cast hk
  refine ⟨F, M, e, r, b, t, he, him, hf, (k : ℚ)⁻¹,
    -((k : ℚ)⁻¹ * correction r (b+t) c), inv_ne_zero hq, ?_⟩
  rw [hf, smul_add, inv_smul_smul₀ hq, neg_smul, mul_smul, add_neg_cancel_right]

end Conversion


/-! ## The augmented minors over an arbitrary ring -/

section Border

variable {R ι γ : Type*} [CommRing R]

def columns (G : Matrix ι γ R) : Submodule R (ι → R) :=
  Submodule.span R (Set.range fun j i => G i j)

/-- Put the added column first. Repetitions of indices just give redundant
equations, so indexing requires no ordering of rows or columns. -/
def border (G : Matrix ι γ R) (w : ι → R) (ρ : Fin (r+1) → ι) (κ : Fin r → γ) :
    Matrix (Fin (r+1)) (Fin (r+1)) R :=
  Matrix.of fun i => Fin.cons (w (ρ i)) (fun j => G (ρ i) (κ j))

theorem map_border {T : Type*} [CommRing T] (φ : R →+* T)
    (G : Matrix ι γ R) (w : ι → R) (ρ : Fin (r+1) → ι) (κ : Fin r → γ) :
    φ (border G w ρ κ).det = (border (G.map φ) (φ ∘ w) ρ κ).det := by
  rw [RingHom.map_det]
  congr 1
  ext i j
  cases j using Fin.cases <;> simp [border]

/-- The fixed-rank hypotheses on the degree-k equations. Neither a global
basis of their image nor a global invertible pivot is required. -/
structure RankPresentation (G : Matrix ι γ R) (r : ℕ) : Prop where
  upper : ∀ j (ρ : Fin (r+1) → ι) (κ : Fin r → γ),
    (border G (fun i => G i j) ρ κ).det = 0
  lower : (1 : R) ∈ Ideal.span {x | ∃ (u : Fin r → ι) (κ : Fin r → γ),
    (G.submatrix u κ).det = x}

/-- Both determinantal rank conditions persist under every ring map. -/
theorem RankPresentation.map {T : Type*} [CommRing T] {G : Matrix ι γ R}
    (h : RankPresentation G r) (φ : R →+* T) : RankPresentation (G.map φ) r := by
  constructor
  · intro j ρ κ
    have he := map_border φ G (fun i => G i j) ρ κ
    rw [h.upper, map_zero] at he
    exact he.symm
  · let J : Ideal T := Ideal.span {x | ∃ (u : Fin r → ι) (κ : Fin r → γ),
      ((G.map φ).submatrix u κ).det = x}
    have hh : Ideal.span {x | ∃ (u : Fin r → ι) (κ : Fin r → γ),
        (G.submatrix u κ).det = x} ≤ J.comap φ := by
      refine Ideal.span_le.mpr ?_
      rintro _ ⟨u, κ, rfl⟩
      rw [SetLike.mem_coe, Ideal.mem_comap, RingHom.map_det]
      exact Ideal.subset_span ⟨u, κ, rfl⟩
    have h1 : φ 1 ∈ J := hh h.lower
    rw [map_one] at h1
    exact h1

private theorem pivot_smul (G : Matrix ι γ R) (w : ι → R)
    (u : Fin r → ι) (κ : Fin r → γ)
    (h : ∀ ρ, (border G w ρ κ).det = 0) :
    (G.submatrix u κ).det • w ∈ columns G := by
  let B (i : ι) := border G w (Fin.cons i u) κ
  let z (j : Fin (r+1)) := (-1 : R)^(j : ℕ) *
    (Matrix.of (fun l k : Fin r =>
      Fin.cons (α := fun _ => R) (w (u l)) (fun t => G (u l) (κ t)) (j.succAbove k))).det
  have hz (i : ι) (j : Fin (r+1)) : (B i).adjugate j 0 = z j := by
    rw [Matrix.adjugate_fin_succ_eq_det_submatrix]
    simp only [Fin.val_zero, zero_add, B, z]
    congr 2
  have h0 : z 0 = (G.submatrix u κ).det := by
    simp only [z, Fin.val_zero, pow_zero, one_mul, Fin.zero_succAbove]
    congr 1
  have he : (G.submatrix u κ).det • w =
      -(∑ j : Fin r, z j.succ • (fun i => G i (κ j))) := by
    funext i
    have hi := (B i).det_eq_sum_mul_adjugate_row 0
    rw [show (B i).det = 0 from h _, Fin.sum_univ_succ] at hi
    simp only [hz, h0] at hi
    simp only [B, border, Matrix.of_apply, Fin.cons_zero, Fin.cons_succ] at hi
    simp only [Pi.smul_apply, smul_eq_mul, Pi.neg_apply, Finset.sum_apply]
    simpa only [mul_comm] using eq_neg_of_add_eq_zero_left hi.symm
  rw [he]
  exact (columns G).neg_mem (Submodule.sum_mem _ fun j _ =>
    (columns G).smul_mem _ (Submodule.subset_span ⟨κ j, rfl⟩))

/-- Scheme-theoretic test. This works in particular in every truncated
polynomial ring and over nonlocal rings. -/
theorem border_iff (G : Matrix ι γ R) (hG : RankPresentation G r) (w : ι → R) :
    (∀ ρ κ, (border G w ρ (κ : Fin r → γ)).det = 0) ↔ w ∈ columns G := by
  constructor
  · intro h
    have hm : ∀ x ∈ Ideal.span {x | ∃ (u : Fin r → ι) (κ : Fin r → γ),
        (G.submatrix u κ).det = x}, x • w ∈ columns G := by
      intro x hx
      induction hx using Submodule.span_induction with
      | mem x hx =>
        obtain ⟨u, κ, rfl⟩ := hx
        exact pivot_smul G w u κ fun ρ => h ρ κ
      | zero => simp
      | add x y _ _ ih jh => rw [add_smul]; exact (columns G).add_mem ih jh
      | smul b x _ ih => rw [smul_eq_mul, mul_smul]; exact (columns G).smul_mem _ ih
    simpa using hm 1 hG.lower
  · intro hw ρ κ
    let L : (ι → R) →ₗ[R] (Fin (r+1) → R) :=
      { toFun := fun v => v ∘ ρ
        map_add' := by intros; rfl
        map_smul' := by intros; rfl }
    let f := (LinearMap.proj (R := R) (φ := fun _ : Fin (r+1) => R) 0).comp
      ((border G 0 ρ κ).cramer.comp L)
    have hf (v : ι → R) : f v = (border G v ρ κ).det := by
      change ((border G 0 ρ κ).updateCol 0 (v ∘ ρ)).det = _
      congr 1
      ext i j
      cases j using Fin.cases <;> simp [border, Matrix.updateCol_ne]
    rw [← hf]
    apply (show columns G ≤ LinearMap.ker f from ?_) hw
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨j, rfl⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker, hf]
    exact hG.upper j ρ κ

end Border


/-! ## Keeping the two degrees separate -/

abbrev Bi (K : Type*) [CommRing K] (m s : ℕ) :=
  MvPolynomial (Fin s) (MvPolynomial (Fin m) K)

def Bidegree {K : Type*} [CommRing K] (p : Bi K m s) (b y : ℕ) : Prop :=
  (∀ i, (p.coeff i).totalDegree ≤ b) ∧ p.totalDegree ≤ y

/-- Degree calculus shared by the determinant of a minor of M and the
bordered determinant of G. Bounds are charged column by column. -/
structure DegreeRules (T : Type*) [CommRing T] where
  ok : T → ℕ → ℕ → Prop
  const : ∀ z : ℤ, ok z 0 0
  add : ∀ {p q b y}, ok p b y → ok q b y → ok (p+q) b y
  mul : ∀ {p q b y b' y'}, ok p b y → ok q b' y' → ok (p*q) (b+b') (y+y')
  zero : ∀ b y, ok 0 b y

section Rules

variable {T σ ι : Type*} [CommRing T] (W : DegreeRules T)

theorem DegreeRules.sum (t : Finset ι) (p : ι → T) {b y : ℕ}
    (h : ∀ i ∈ t, W.ok (p i) b y) : W.ok (∑ i ∈ t, p i) b y := by
  induction t using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact W.zero _ _
  | insert i t hi ih =>
    rw [Finset.sum_insert hi]
    exact W.add (h i (Finset.mem_insert_self ..)) (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

theorem DegreeRules.det [Fintype ι] [DecidableEq ι]
    (P : Matrix ι ι T) (b y : ι → ℕ) (h : ∀ i j, W.ok (P i j) (b j) (y j)) :
    W.ok P.det (∑ j, b j) (∑ j, y j) := by
  rw [Matrix.det_apply']
  apply W.sum
  intro π _
  have hp (t : Finset ι) :
      W.ok (∏ j ∈ t, P (π j) j) (∑ j ∈ t, b j) (∑ j ∈ t, y j) := by
    induction t using Finset.induction_on with
    | empty => simpa using W.const 1
    | insert j t hj ih =>
      rw [Finset.prod_insert hj, Finset.sum_insert hj, Finset.sum_insert hj]
      exact W.mul (h _ _) ih
  simpa only [zero_add] using W.mul (W.const π.sign) (hp Finset.univ)

def DegreeRules.onCoeffs (σ : Type*) : DegreeRules (MvPolynomial σ T) where
  ok p b y := ∀ i, W.ok (p.coeff i) b y
  const z i := by
    rw [← map_intCast (C : T →+* MvPolynomial σ T), coeff_C]
    split
    · exact W.const _
    · exact W.zero _ _
  add h k i := by simp only [AddMonoidAlgebra.coeff_add, Finsupp.add_apply]; exact W.add (h i) (k i)
  mul h k i := by rw [coeff_mul]; exact W.sum _ _ fun j _ => W.mul (h _) (k _)
  zero b y i := W.zero _ _

end Rules

section Degrees

variable {K : Type*} [Field K] {ι γ : Type*}

theorem base_bound (f : MvPolynomial (Fin m) K) (hf : f.totalDegree ≤ A) :
    Bidegree (C f : Bi K m s) A 0 := by
  refine ⟨fun i => ?_, (totalDegree_C _).le⟩
  rw [coeff_C]
  split <;> simp [hf]

def biRules (K : Type*) [Field K] (m s : ℕ) : DegreeRules (Bi K m s) where
  ok := Bidegree
  const z := by
    rw [← map_intCast (C : MvPolynomial (Fin m) K →+* Bi K m s)]
    apply base_bound
    rw [← map_intCast (C : K →+* MvPolynomial (Fin m) K), totalDegree_C]
  add h k := by
    refine ⟨fun i => ?_, (totalDegree_add ..).trans (max_le h.2 k.2)⟩
    simp only [AddMonoidAlgebra.coeff_add, Finsupp.add_apply]
    exact (totalDegree_add ..).trans (max_le (h.1 i) (k.1 i))
  mul h k := by
    refine ⟨fun i => ?_, (totalDegree_mul ..).trans (Nat.add_le_add h.2 k.2)⟩
    rw [coeff_mul]
    exact totalDegree_finsetSum_le fun _ _ =>
      (totalDegree_mul ..).trans (Nat.add_le_add (h.1 _) (k.1 _))
  zero b y := by simp [Bidegree]

/-- The forms in the chosen linear system remain constant in the base. -/
def pencilEntry (m : ℕ) (f : Fin s → MvPolynomial ι K) : MvPolynomial ι (Bi K m s) :=
  ∑ j, C (X j) * map (C.comp C : K →+* Bi K m s) (f j)

theorem pencil_bound (f : Fin s → MvPolynomial ι K) (i : ι →₀ ℕ) :
    Bidegree ((pencilEntry m f).coeff i) 0 1 := by
  rw [pencilEntry, coeff_sum]
  apply (biRules K m s).sum
  intro j _
  rw [coeff_C_mul, coeff_map, RingHom.comp_apply]
  have hx : Bidegree (X j : Bi K m s) 0 1 := by
    refine ⟨fun v => ?_, (totalDegree_X _).le⟩
    rw [coeff_X]
    split <;> simp
  exact (biRules K m s).mul hx (base_bound _ (totalDegree_C _).le)

abbrev Selection (d : ℕ) := (Fin (d+1) → Fin (2*d)) × (Fin (d+1) → Fin (2*d))

def largeMinor (m : ℕ) (M : Fin s → SquareForms K a d) (z : Selection d) :=
  (Matrix.of fun i j => pencilEntry m (fun t => M t (z.1 i) (z.2 j))).det

theorem largeMinor_bound (M : Fin s → SquareForms K a d) (z : Selection d)
    (i : Fin (a+1) →₀ ℕ) : Bidegree ((largeMinor m M z).coeff i) 0 (d+1) := by
  let W := (biRules K m s).onCoeffs (Fin (a+1))
  have h := W.det (Matrix.of fun i j => pencilEntry m (fun t => M t (z.1 i) (z.2 j)))
    (fun _ => 0) (fun _ => 1) (fun _ _ b => pencil_bound _ b)
  simp only [Finset.sum_const_zero, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    smul_eq_mul, mul_one] at h
  exact h i

theorem border_bound (G : Matrix ι γ (Bi K m s)) (w : ι → Bi K m s)
    (hG : ∀ i j, Bidegree (G i j) A 0) (hw : ∀ i, Bidegree (w i) 0 (d+1))
    (ρ : Fin (r+1) → ι) (κ : Fin r → γ) :
    Bidegree (border G w ρ κ).det (r*A) (d+1) := by
  have h := (biRules K m s).det (border G w ρ κ)
    (Fin.cons 0 (fun _ => A)) (Fin.cons (d+1) (fun _ => 0)) (by
      intro i j
      cases j using Fin.cases
      · exact hw _
      · exact hG _ _)
  simpa [Fin.sum_univ_succ, biRules] using h

end Degrees


/-! ## The closed incidence and its open subset -/

def L (a d e : ℕ) := ((d+1)*e + a).choose a

def D_e (A a d e : ℕ) := max 1 A * (1 + L a d e)

def C₀ (A a d : ℕ) := max 1 A * (1 + (d+1+a)^a) + a

theorem degree_growth (A a d e : ℕ) :
    1 ≤ D_e A a d e ∧ D_e A a d e ≤ C₀ A a d * (e+2)^C₀ A a d := by
  have hp : 1 ≤ (e+2)^a := Nat.one_le_pow _ _ (by omega)
  have hL : L a d e ≤ (d+1+a)^a * (e+2)^a := by
    rw [← mul_pow]
    exact (Nat.choose_le_pow _ _).trans (Nat.pow_le_pow_left (by nlinarith) _)
  have hC : a ≤ C₀ A a d := Nat.le_add_left ..
  constructor
  · unfold D_e; exact Nat.mul_pos (by omega) (by omega)
  calc
    D_e A a d e ≤ max 1 A * ((e+2)^a + (d+1+a)^a * (e+2)^a) :=
      Nat.mul_le_mul_left _ (Nat.add_le_add hp hL)
    _ = max 1 A * (1 + (d+1+a)^a) * (e+2)^a := by ring
    _ ≤ _ := Nat.mul_le_mul (Nat.le_add_right _ _) (Nat.pow_le_pow_right (by omega) hC)

abbrev Row (a d e : ℕ) := Sym (Fin (a+1)) ((d+1)*e)

theorem row_count (a d e : ℕ) : Fintype.card (Row a d e) = L a d e := by
  simp only [Row, Sym.card_sym_eq_choose, Fintype.card_fin, L,
    show a+1+(d+1)*e-1 = (d+1)*e+a by omega]
  exact Nat.choose_symm_of_eq_add (by omega)

section Incidence

variable {K : Type} [Field K] {e₀ : ℕ}

def minorColumn (m e : ℕ) (M : Fin s → SquareForms K a d) (z : Selection d)
    (i : Row a d e) := (largeMinor m M z).coeff (Sym.equivNatSum _ _ i).val

private theorem hom_sign {T σ : Type*} [CommRing T] (z : ℤ) (p : MvPolynomial σ T)
    {n : ℕ} (hp : p.IsHomogeneous n) : ((z : MvPolynomial σ T)*p).IsHomogeneous n := by
  rw [← map_intCast (C : T →+* MvPolynomial σ T)]
  exact hp.C_mul _

theorem largeMinor_homogeneous (M : Fin s → SquareForms K a d)
    (hM : ∀ j i k, (M j i k).IsHomogeneous e) (z : Selection d) :
    (largeMinor m M z).IsHomogeneous ((d+1)*e) := by
  rw [largeMinor, Matrix.det_apply']
  refine IsHomogeneous.sum _ _ _ fun π _ => ?_
  apply hom_sign
  rw [show (d+1)*e = ∑ _ : Fin (d+1), e by simp]
  refine IsHomogeneous.prod _ _ (fun _ => e) fun j _ => ?_
  simp only [Matrix.of_apply, pencilEntry]
  refine IsHomogeneous.sum _ _ _ fun t _ => ?_
  exact ((hM t _ _).map (C.comp C : K →+* Bi K m s)).C_mul _

/-- The stable presentation supplied by relative generation and base change.
The submodule of relations on a test ring is the image of the specialized
generator matrix. The rank hypotheses concern G alone, independently of M. -/
structure Presentation (K : Type) [Field K] (m s a d A e₀ e : ℕ) where
  base : Finset (MvPolynomial (Fin m) K)
  base_deg : ∀ f ∈ base, f.totalDegree ≤ A
  n : ℕ
  G : Matrix (Row a d e) (Fin n) (MvPolynomial (Fin m) K)
  gen_deg : ∀ i j, (G i j).totalDegree ≤ A
  r : ℕ
  rank_le : r ≤ Fintype.card (Row a d e)
  base_rank : e₀ ≤ e → RankPresentation (G.map (Ideal.Quotient.mk (Ideal.span (base : Set _)))) r

variable (P : Presentation K m s a d A e₀ e) (M : Fin s → SquareForms K a d)

/-- It suffices to know the rank over the coordinate ring of the base. -/
theorem Presentation.stable (he : e₀ ≤ e) {T : Type} [CommRing T] (φ : Bi K m s →+* T)
    (hb : ∀ f ∈ P.base, φ (C f) = 0) : RankPresentation ((P.G.map C).map φ) P.r := by
  let ψ : MvPolynomial (Fin m) K →+* T := φ.comp C
  have hk : Ideal.span (P.base : Set _) ≤ RingHom.ker ψ :=
    Ideal.span_le.mpr fun f hf => RingHom.mem_ker.mpr (hb f hf)
  exact (P.base_rank he).map (Ideal.Quotient.lift _ ψ fun _ h => RingHom.mem_ker.mp (hk h))

abbrev BorderIndex := Selection d × (Fin (P.r+1) → Row a d e) × (Fin P.r → Fin P.n)

def augmented (i : BorderIndex P) : Bi K m s :=
  (border (P.G.map C) (minorColumn m e M i.1) i.2.1 i.2.2).det

def equations : Set (Bi K m s) :=
  C '' (P.base : Set _) ∪ Set.range (augmented P M)

theorem equations_finite : (equations P M).Finite :=
  (P.base.finite_toSet.image _).union (Set.finite_range _)

theorem equations_bound (p : Bi K m s) (hp : p ∈ equations P M) :
    Bidegree p (D_e A a d e) (d+1) := by
  have hA : A ≤ max 1 A := le_max_right _ _
  rcases hp with ⟨f, hf, rfl⟩ | ⟨i, rfl⟩
  · have h := base_bound (s := s) f (P.base_deg f hf)
    exact ⟨fun b => (h.1 b).trans (hA.trans (Nat.le_mul_of_pos_right _ (by omega))),
      h.2.trans (Nat.zero_le _)⟩
  · have h := border_bound (P.G.map C) (minorColumn m e M i.1)
      (fun j k => base_bound _ (P.gen_deg j k)) (fun _ => largeMinor_bound _ _ _) i.2.1 i.2.2
    have hr := P.rank_le.trans_eq (row_count ..)
    have hle : P.r*A ≤ D_e A a d e := by
      rw [Nat.mul_comm, D_e]
      exact Nat.mul_le_mul hA (by omega)
    exact ⟨fun b => (h.1 b).trans hle, h.2⟩

/-- Vanishing in degree k modulo the equations of X. -/
def LargeVanish {T : Type} [CommRing T] (φ : Bi K m s →+* T) : Prop :=
  (∀ f ∈ P.base, φ (C f) = 0) ∧
    ∀ z, φ ∘ minorColumn m e M z ∈ columns ((P.G.map C).map φ)

theorem equations_base_change (he : e₀ ≤ e) {T : Type} [CommRing T]
    (φ : Bi K m s →+* T) :
    (∀ p ∈ equations P M, φ p = 0) ↔ LargeVanish P M φ := by
  constructor
  · intro h
    have hb : ∀ f ∈ P.base, φ (C f) = 0 := fun f hf => h _ (.inl ⟨f, hf, rfl⟩)
    refine ⟨hb, fun z => (border_iff _ (P.stable he φ hb) _).mp ?_⟩
    intro ρ κ
    rw [← map_border]
    exact h _ (.inr ⟨(z, ρ, κ), rfl⟩)
  · rintro ⟨hb, hm⟩ p (⟨f, hf, rfl⟩ | ⟨i, rfl⟩)
    · exact hb f hf
    · rw [augmented, map_border]
      exact (border_iff _ (P.stable he φ hb) _).mpr (hm i.1) _ _

abbrev SmallIndex (d : ℕ) := (Fin d → Fin (2*d)) × (Fin d → Fin (2*d))

def smallMinor (m : ℕ) (z : SmallIndex d) :=
  (Matrix.of fun i j => pencilEntry m (fun t => M t (z.1 i) (z.2 j))).det

/-- The total projective family over the parameter space. A section of
a twist has a closed zero set, and projection is proper. -/
structure FibreGeometry (K : Type) [Field K] (m s a : ℕ) where
  X : Type
  topology : TopologicalSpace X
  proj : X → PrimeSpectrum (Bi K m s)
  proper : @IsClosedMap X _ topology _ proj
  zeros : MvPolynomial (Fin (a+1)) (Bi K m s) → Set X
  closed : ∀ f, @IsClosed X topology (zeros f)

variable (Y : FibreGeometry K m s a)

def smallCover : Set (PrimeSpectrum (Bi K m s)) :=
  {p | ∀ x, Y.proj x = p → ∃ z, x ∉ Y.zeros (smallMinor M m z)}

theorem smallCover_open : IsOpen (smallCover M Y) := by
  let _ := Y.topology
  have he : smallCover M Y = (Y.proj '' (⋂ z, Y.zeros (smallMinor M m z)))ᶜ := by
    ext p
    simp [smallCover, Set.mem_image, not_and, Classical.not_forall, imp_iff_not_or, or_comm]
  rw [he]
  exact (Y.proper _ (isClosed_iInter fun z => Y.closed _)).isOpen_compl

def constantRank : Set (PrimeSpectrum (Bi K m s)) :=
  {p | LargeVanish P M (T := Bi K m s ⧸ p.asIdeal) (Ideal.Quotient.mk p.asIdeal)} ∩ smallCover M Y

/-- §3. The equations are finite and cut out the scheme-theoretic upper
rank condition on every test algebra. The lower rank condition is open. -/
theorem lemma_equations (he : e₀ ≤ e) (hM : ∀ j i k, (M j i k).IsHomogeneous e) :
    (∀ z, (largeMinor m M z).IsHomogeneous ((d+1)*e)) ∧
    (equations P M).Finite ∧
    (∀ p ∈ equations P M, Bidegree p (D_e A a d e) (d+1)) ∧
    1 ≤ D_e A a d e ∧ D_e A a d e ≤ C₀ A a d * (e+2)^C₀ A a d ∧
    (∀ {T : Type} [CommRing T] (φ : Bi K m s →+* T),
      (∀ p ∈ equations P M, φ p = 0) ↔ LargeVanish P M φ) ∧
    IsClosed (PrimeSpectrum.zeroLocus (equations P M)) ∧ IsOpen (smallCover M Y) ∧
    constantRank P M Y = PrimeSpectrum.zeroLocus (equations P M) ∩ smallCover M Y := by
  obtain ⟨hD, hC⟩ := degree_growth A a d e
  refine ⟨largeMinor_homogeneous M hM, equations_finite P M, equations_bound P M, hD, hC,
    fun φ => equations_base_change P M he φ, PrimeSpectrum.isClosed_zeroLocus _,
    smallCover_open M Y, ?_⟩
  ext p
  simp only [constantRank, Set.mem_inter_iff, Set.mem_ofPred_eq, PrimeSpectrum.mem_zeroLocus,
    ← equations_base_change P M he, Ideal.Quotient.eq_zero_iff_mem]
  rfl

end Incidence


/-! ## Monomial graph. The constant slot is omitted. -/

def q (m s D : ℕ) := (m+D).choose m - 1 + s

def l (d : ℕ) := d+2

def R (m s d D : ℕ) := D^m * l d ^ (m+s)

def radicalExponent (m s d D : ℕ) := q m s D * l d * R m s d D

abbrev BoundedExp (m D : ℕ) := {b : Fin m →₀ ℕ // b.degree ≤ D}

def pad (m D : ℕ) : BoundedExp m D ≃ Sym (Fin (m+1)) D := by
  refine Equiv.trans ?_ (Sym.equivNatSum _ _).symm
  have hs (b : Fin (m+1) →₀ ℕ) : b.degree = b 0 + b.tail.degree := by
    simp [Finsupp.degree_eq_sum, Fin.sum_univ_succ, Finsupp.tail_apply]
  refine ⟨fun b => ⟨Finsupp.cons (D-b.val.degree) b.val, ?_⟩,
    fun b => ⟨b.val.tail, ?_⟩, ?_, ?_⟩
  · change (Finsupp.cons _ _).degree = _
    rw [hs, Finsupp.cons_zero, Finsupp.tail_cons, Nat.sub_add_cancel b.property]
  · have h : b.val.degree = D := b.property
    rw [hs] at h
    omega
  · intro b
    exact Subtype.ext (Finsupp.tail_cons ..)
  · intro b
    have h : b.val.degree = D := b.property
    rw [hs] at h
    apply Subtype.ext
    change Finsupp.cons (D-b.val.tail.degree) b.val.tail = b.val
    rw [show D-b.val.tail.degree = b.val 0 by omega, Finsupp.cons_tail]

instance (m D : ℕ) : Fintype (BoundedExp m D) := Fintype.ofEquiv _ (pad m D).symm

def origin (m D : ℕ) : BoundedExp m D := ⟨0, by simp⟩

abbrev GraphVars (m s D : ℕ) :=
  {b : BoundedExp m D // ¬ b = origin m D} ⊕ Fin s

theorem graph_count (m s D : ℕ) : Fintype.card (GraphVars m s D) = q m s D := by
  simp only [GraphVars, Fintype.card_sum, Fintype.card_subtype_compl, Fintype.card_subtype_eq,
    Fintype.card_congr (pad m D), Sym.card_sym_eq_choose, Fintype.card_fin, q,
    show m+1+D-1 = m+D by omega, Nat.choose_symm_of_eq_add (show m+D = m+D from rfl)]

section Graph

variable {K : Type} [Field K]

abbrev GraphRing (K : Type) [Field K] (m s D : ℕ) := MvPolynomial (GraphVars m s D) K

def graphMap (K : Type) [Field K] (m s D : ℕ) : GraphRing K m s D →+* Bi K m s :=
  eval₂Hom (C.comp C) (Sum.elim (fun b => C (monomial b.val.val 1)) X)

theorem graph_surjective (hD : 1 ≤ D) :
    Function.Surjective (graphMap K m s D) := by
  let φ := graphMap K m s D
  have hb (p : MvPolynomial (Fin m) K) : ∃ g, φ g = C p := by
    induction p using MvPolynomial.induction_on with
    | C k => exact ⟨C k, by simp [φ, graphMap]⟩
    | add p t hp ht =>
      obtain ⟨g, hg⟩ := hp
      obtain ⟨f, hf⟩ := ht
      exact ⟨g+f, by rw [map_add, hg, hf, map_add]⟩
    | mul_X p i hp =>
      obtain ⟨g, hg⟩ := hp
      let b : BoundedExp m D := ⟨Finsupp.single i 1, by simpa using hD⟩
      have hn : b ≠ origin m D := by
        intro h
        have := congrArg (fun v : BoundedExp m D => v.val i) h
        simp [b, origin] at this
      refine ⟨g * X (.inl ⟨b, hn⟩), ?_⟩
      rw [map_mul, hg, map_mul]
      simp [φ, graphMap, b, X]
  intro p
  change ∃ g, φ g = p
  induction p using MvPolynomial.induction_on with
  | C k => exact hb k
  | add p t hp ht =>
    obtain ⟨g, hg⟩ := hp
    obtain ⟨f, hf⟩ := ht
    exact ⟨g+f, by rw [map_add, hg, hf]⟩
  | mul_X p i hp =>
    obtain ⟨g, hg⟩ := hp
    exact ⟨g * X (.inr i), by rw [map_mul, hg]; simp [φ, graphMap]⟩

/-- A degree-D base polynomial becomes affine-linear in the graph variables. -/
def liftTerm (s D : ℕ) (b : Fin m →₀ ℕ) (k : K) : GraphRing K m s D :=
  if hb : b.degree ≤ D then
    if hn : (⟨b, hb⟩ : BoundedExp m D) = origin m D then C k
    else C k * X (.inl ⟨⟨b, hb⟩, hn⟩)
  else 0

def liftBase (s D : ℕ) (p : MvPolynomial (Fin m) K) : GraphRing K m s D :=
  ∑ b ∈ p.support, liftTerm s D b (p.coeff b)

theorem liftBase_degree (p : MvPolynomial (Fin m) K) :
    (liftBase s D p).totalDegree ≤ 1 := by
  refine totalDegree_finsetSum_le fun i _ => ?_
  unfold liftTerm
  split
  · split
    · simp
    · exact (totalDegree_mul ..).trans (by simp)
  · simp

theorem graph_liftBase (p : MvPolynomial (Fin m) K) (h : p.totalDegree ≤ D) :
    graphMap K m s D (liftBase s D p) = C p := by
  rw [liftBase, map_sum]
  conv_rhs => rw [p.as_sum, map_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hd : i.degree ≤ D := (le_totalDegree hi).trans h
  rw [liftTerm, dite_eq_left hd]
  split
  · rename_i hz
    have hi0 : i = 0 := congrArg Subtype.val hz
    subst i
    simp [graphMap]
  · rw [map_mul, graphMap, eval₂Hom_C, eval₂Hom_X', RingHom.comp_apply, Sum.elim_inl,
      ← map_mul, C_mul_monomial, mul_one]

def liftEquation (D : ℕ) (p : Bi K m s) : GraphRing K m s D :=
  ∑ j ∈ p.support, liftBase s D (p.coeff j) * rename Sum.inr (monomial j (1 : K))

theorem graph_lift (p : Bi K m s) (hp : Bidegree p D (d+1)) :
    graphMap K m s D (liftEquation D p) = p ∧ (liftEquation D p).totalDegree ≤ l d := by
  constructor
  · rw [liftEquation, map_sum]
    conv_rhs => rw [p.as_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_mul, graph_liftBase _ (hp.1 i)]
    have he : graphMap K m s D (rename Sum.inr (monomial i (1 : K))) = monomial i 1 := by
      rw [graphMap, eval₂Hom_rename]
      change eval₂Hom (C.comp C) X (monomial i (1 : K)) = _
      rw [← map_eq_eval₂Hom_C_comp, map_monomial, map_one]
    rw [he, C_mul_monomial, mul_one]
  · refine totalDegree_finsetSum_le fun i hi => (totalDegree_mul ..).trans ?_
    have hy := (totalDegree_rename_le (Sum.inr (α := {b : BoundedExp m D // ¬ b = origin m D}))
      (monomial i (1 : K))).trans ((totalDegree_monomial_le ..).trans (le_totalDegree hi))
    exact (Nat.add_le_add (liftBase_degree _) (hy.trans hp.2)).trans (by unfold l; omega)

/-- The defining ideal in the ambient graph coordinates, with all original
scheme structure retained. -/
def graphIdeal (D : ℕ) (E : Set (Bi K m s)) :=
  (Ideal.span E).comap (graphMap K m s D)

theorem graphIdeal_eq (E : Set (Bi K m s)) (hD : 1 ≤ D)
    (hE : ∀ p ∈ E, Bidegree p D (d+1)) :
    graphIdeal D E = RingHom.ker (graphMap K m s D) ⊔ Ideal.span (liftEquation D '' E) := by
  have he : graphMap K m s D '' (liftEquation D '' E) = E := by
    ext p
    constructor
    · rintro ⟨_, ⟨t, ht, rfl⟩, rfl⟩
      rwa [(graph_lift t (hE t ht)).1]
    · intro hp
      exact ⟨_, ⟨p, hp, rfl⟩, (graph_lift p (hE p hp)).1⟩
  rw [graphIdeal, ← he] -- only the defining image is needed on the left
  rw [← Ideal.map_span, Ideal.comap_map_of_surjective _ (graph_surjective hD),
    ← RingHom.ker_eq_comap_bot, he, sup_comm]

end Graph


/-! ## From a single proper intersection to simultaneous cuts -/

section Cutting

variable {K σ : Type} [Field K] [Fintype σ]

abbrev Aff (K σ : Type) [Field K] := MvPolynomial σ K

/-- The irreducible components are the actual minimal primes. -/
def components (I : Ideal (Aff K σ)) : Finset (Ideal (Aff K σ)) :=
  (Ideal.finite_minimalPrimes_of_isNoetherianRing _ I).toFinset

@[simp] theorem mem_components {I P : Ideal (Aff K σ)} :
    P ∈ components I ↔ P ∈ I.minimalPrimes := Set.Finite.mem_toFinset _

theorem components_prime (P : Ideal (Aff K σ)) (hp : P.IsPrime) : components P = {P} := by
  ext Q
  rw [mem_components, Ideal.minimalPrimes_eq_subsingleton_self, Set.mem_singleton_iff,
    Finset.mem_singleton]

/-- Krull dimension of an affine component. Only evaluated on proper primes. -/
def affineDim (P : Ideal (Aff K σ)) :=
  ((ringKrullDim (Aff K σ ⧸ P)).unbotD 0).toNat

theorem component_dimension (P : Ideal (Aff K σ)) (hp : P.IsPrime) :
    ringKrullDim (Aff K σ ⧸ P) = (affineDim P : WithBot ENat) := by
  have hnn : 0 ≤ ringKrullDim (Aff K σ ⧸ P) := ringKrullDim_nonneg_of_nontrivial
  have hle : ringKrullDim (Aff K σ ⧸ P) ≤ (Nat.card σ : WithBot ENat) := by
    refine (ringKrullDim_quotient_le P).trans ?_
    simp [Aff]
  obtain ⟨v, hv⟩ := WithBot.ne_bot_iff_exists.mp (ne_of_gt (lt_of_lt_of_le
    (show (⊥ : WithBot ENat) < 0 from WithBot.bot_lt_coe _) hnn))
  rw [← hv] at hle
  have hfin : v ≠ ⊤ := ne_top_of_le_ne_top (ENat.natCast_ne_top _) (WithBot.coe_le_coe.mp hle)
  obtain ⟨n, rfl⟩ := ENat.ne_top_iff_exists.mp hfin
  unfold affineDim
  rw [← hv, WithBot.unbotD_coe, ENat.toNat_natCast]
  rfl

/-- The added equation is a nonzero divisor in the domain of the parent. -/
theorem dimension_drop (P : Ideal (Aff K σ)) (hp : P.IsPrime) (f : Aff K σ) (hf : f ∉ P)
    (Q : Ideal (Aff K σ)) (hQ : Q ∈ components (P ⊔ Ideal.span {f})) :
    affineDim Q < affineDim P := by
  have h := mem_components.mp hQ
  obtain ⟨hle, hmem⟩ := sup_le_iff.mp h.le
  have hn : Ideal.Quotient.mk P f ≠ 0 := fun he => hf (Ideal.Quotient.eq_zero_iff_mem.mp he)
  have hd := ringKrullDim_succ_le_of_surjective (Ideal.Quotient.factor hle)
    (Ideal.Quotient.factor_surjective hle) (mem_nonZeroDivisors_of_ne_zero hn)
    (by rw [Ideal.Quotient.factor_mk, Ideal.Quotient.eq_zero_iff_mem]
        exact Q.span_singleton_le_iff_mem.mp hmem)
  rw [component_dimension P hp, component_dimension Q h.isPrime, ← Nat.cast_one,
    ← Nat.cast_add] at hd
  exact ENat.natCast_le_natCast.mp (WithBot.coe_le_coe.mp hd)

theorem graph_dimension (hD : 1 ≤ D) :
    affineDim (RingHom.ker (graphMap K m s D)) = m+s := by
  unfold affineDim
  rw [ringKrullDim_eq_of_ringEquiv
    ((graphMap K m s D).quotientKerEquivOfSurjective (graph_surjective hD))]
  have h : ringKrullDim (Bi K m s) = ((m+s : ℕ) : WithBot ENat) := by
    simp [Bi]
  rw [h, ← WithBot.coe_natCast, WithBot.unbotD_coe, ENat.toNat_natCast]

/-- Degree-n part of the homogenized coordinate ring, written as the span
of all affine monomials of degree at most n modulo the ideal. -/
def hilbert (P : Ideal (Aff K σ)) (n : ℕ) : ℕ :=
  Module.finrank K (Submodule.span K (Set.range (fun b : {b : σ →₀ ℕ // b.degree ≤ n} =>
    Ideal.Quotient.mk P (monomial b.val 1))))

open Filter in
/-- Hilbert-function normalization of degree. The limsup suffices for upper
bounds. When the Hilbert polynomial is used the ratio tends to the integral
degree, as recorded by `degree_of_limit`. -/
def projectiveDegree (P : Ideal (Aff K σ)) : ℕ :=
  ⌈limsup (fun n : ℕ => (hilbert P n : ℝ) / ((n + affineDim P).choose (affineDim P) : ℝ))
    atTop⌉₊

open Filter Topology in
omit [Fintype σ] in
theorem degree_of_limit (P : Ideal (Aff K σ)) (b : ℕ)
    (h : Tendsto (fun n : ℕ => (hilbert P n : ℝ) / ((n + affineDim P).choose (affineDim P) : ℝ))
      atTop (𝓝 (b : ℝ))) : projectiveDegree P = b := by
  rw [projectiveDegree, h.limsup_eq, Nat.ceil_natCast]

/-- A graph monomial pulls back to a *single* monomial. Each parameter
exponent occupies a whole degree slot, just like a base monomial of degree D. -/
theorem graph_monomial (K : Type) [Field K] (b : GraphVars m s D →₀ ℕ) :
    ∃ (x : Fin m →₀ ℕ) (y : Fin s →₀ ℕ),
      x.degree + D*y.degree ≤ D*b.degree ∧
      graphMap K m s D (monomial b 1) = monomial y (monomial x 1) := by
  induction b using Finsupp.induction₂ with
  | zero => exact ⟨0, 0, by simp, by simp⟩
  | add_single j e b _ _ ih =>
    obtain ⟨x, y, hxy, he⟩ := ih
    rw [monomial_add_single, map_mul, map_pow, he, map_add, Finsupp.degree_single, Nat.mul_add]
    cases j with
    | inl i =>
      refine ⟨x + e • i.val.val, y, ?_, ?_⟩
      · rw [map_add, map_nsmul, smul_eq_mul]
        have hi := Nat.mul_le_mul_right e i.val.property
        rw [mul_comm e]
        omega
      · rw [graphMap, eval₂Hom_X', Sum.elim_inl, ← map_pow, monomial_pow, one_pow,
          C_apply, monomial_mul_monomial, monomial_mul_monomial, add_zero, mul_one]
    | inr j =>
      refine ⟨x, y + Finsupp.single j e, ?_, ?_⟩
      · rw [map_add, Finsupp.degree_single, Nat.mul_add]
        omega
      · rw [graphMap, eval₂Hom_X', Sum.elim_inr, monomial_add_single]

abbrev GraphSlot (m s D n : ℕ) := (Fin m → Fin D) × BoundedExp (m+s) n

def slotValue (K : Type) [Field K] {n : ℕ} (v : GraphSlot m s D n) : Bi K m s :=
  monomial (Finsupp.equivFunOnFinite.symm (fun i => v.2.val (Fin.natAdd m i)))
    (monomial (Finsupp.equivFunOnFinite.symm
      (fun i => (v.1 i).val + D * v.2.val (Fin.castAdd s i))) 1)

/-- Encode x by its m remainders and m quotients modulo D. Together with y
the quotients have sum at most n. -/
theorem slot_covers (K : Type) [Field K] {n : ℕ} (hD : 1 ≤ D)
    (x : Fin m →₀ ℕ) (y : Fin s →₀ ℕ) (h : x.degree + D*y.degree ≤ D*n) :
    ∃ v : GraphSlot m s D n, slotValue K v = monomial y (monomial x 1) := by
  let z : Fin m → ℕ := fun i => x i / D
  let b : Fin (m+s) →₀ ℕ := Finsupp.equivFunOnFinite.symm (Fin.append z y)
  have hz : D * (∑ i, z i) ≤ x.degree := by
    rw [Finset.mul_sum, Finsupp.degree_eq_sum]
    exact Finset.sum_le_sum fun i _ => Nat.mul_div_le (x i) D
  have hb : b.degree ≤ n := by
    rw [Finsupp.degree_eq_sum, Fin.sum_univ_add]
    change (∑ i, Fin.append z y (Fin.castAdd s i)) +
      (∑ j, Fin.append z y (Fin.natAdd m j)) ≤ n
    simp only [Fin.append_left, Fin.append_right, ← Finsupp.degree_eq_sum]
    apply Nat.le_of_mul_le_mul_left _ hD
    rw [Nat.mul_add]
    exact (Nat.add_le_add hz le_rfl).trans h
  let v : GraphSlot m s D n := (fun i => ⟨x i % D, Nat.mod_lt _ hD⟩, ⟨b,hb⟩)
  refine ⟨v, ?_⟩
  have he : Finsupp.equivFunOnFinite.symm (fun i => v.2.val (Fin.natAdd m i)) = y := by
    ext i
    exact Fin.append_right z y i
  have hx : Finsupp.equivFunOnFinite.symm
      (fun i => (v.1 i).val + D * v.2.val (Fin.castAdd s i)) = x := by
    ext i
    change x i % D + D * Fin.append z y (Fin.castAdd s i) = x i
    rw [Fin.append_left]
    exact Nat.mod_add_div _ _
  rw [slotValue, he, hx]

theorem graph_hilbert (K : Type) [Field K] (hD : 1 ≤ D) (m s n : ℕ) :
    hilbert (RingHom.ker (graphMap K m s D)) n ≤ D^m * (n+(m+s)).choose (m+s) := by
  let φ := graphMap K m s D
  let E := φ.quotientKerEquivOfSurjective (graph_surjective hD)
  let W := fun i : GraphSlot m s D n => E.symm (slotValue K i)
  have _ : Module.Finite K (Submodule.span K (Set.range W)) :=
    Module.Finite.span_of_finite K (Set.finite_range W)
  refine le_trans (Submodule.finrank_mono (t := Submodule.span K (Set.range W)) ?_)
    ((finrank_range_le_card (R := K) W).trans ?_)
  · refine Submodule.span_le.mpr ?_
    rintro _ ⟨b, rfl⟩
    obtain ⟨x, y, hxy, he⟩ := graph_monomial K b.val
    obtain ⟨v, hv⟩ := slot_covers K hD x y (hxy.trans (Nat.mul_le_mul_left _ b.property))
    refine Submodule.subset_span ⟨v, ?_⟩
    apply E.injective
    unfold W
    rw [RingEquiv.apply_symm_apply, hv]
    exact he.symm
  · have h : (m+s+1+n-1).choose n = (n+(m+s)).choose (m+s) := by
      rw [show m+s+1+n-1 = n+(m+s) by omega]
      exact Nat.choose_symm_of_eq_add (by omega)
    simp only [GraphSlot, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin,
      Fintype.card_congr (pad (m+s) n), Sym.card_sym_eq_choose, h, le_refl]

open Filter in
theorem graph_degree_le (K : Type) [Field K] (hD : 1 ≤ D) (m s : ℕ) :
    projectiveDegree (RingHom.ker (graphMap K m s D)) ≤ D^m := by
  rw [projectiveDegree, graph_dimension hD, Nat.ceil_le]
  refine limsup_le_of_le (isCoboundedUnder_le_of_le _ (x := (0 : ℝ)) (fun _ => by positivity))
    (Eventually.of_forall fun n => ?_)
  have hp : 0 < (n+(m+s)).choose (m+s) := Nat.choose_pos (by omega)
  apply (div_le_iff₀ (by exact_mod_cast hp : (0 : ℝ) < (n+(m+s)).choose (m+s))).mpr
  exact_mod_cast graph_hilbert K hD m s n

/-- Classical intersection input for one proper cut. In the Chow coordinates
of a b-dimensional parent the eliminant has b blocks, and each child's Chow
form divides it. This is the field version of the input to AS_A2.generic_bezout. -/
structure ChowCuts (K σ : Type) [Field K] [Fintype σ] : Prop where
  chow : ∀ P : Ideal (Aff K σ), P.IsPrime → ∀ f : Aff K σ, f ∉ P → 0 < affineDim P →
    ∃ (n : ℕ) (G : Aff K (Fin n)) (F : Ideal (Aff K σ) → Aff K (Fin n)),
      G ≠ 0 ∧ G.totalDegree ≤ affineDim P * (f.totalDegree * projectiveDegree P) ∧
      (∀ Q ∈ components (P ⊔ Ideal.span {f}),
        (F Q).totalDegree = affineDim P * projectiveDegree Q ∧ F Q ∣ G) ∧
      ∀ Q ∈ components (P ⊔ Ideal.span {f}), ∀ Q' ∈ components (P ⊔ Ideal.span {f}),
        Q ≠ Q' → IsRelPrime (F Q) (F Q')

omit [Fintype σ] in
private theorem product_degree {ι : Type*} (F : ι → Aff K σ) (t : Finset ι)
    (hn : ∏ i ∈ t, F i ≠ 0) :
    (∏ i ∈ t, F i).totalDegree = ∑ i ∈ t, (F i).totalDegree := by
  induction t using Finset.induction_on with
  | empty => simp
  | insert i t hi ih =>
    rw [Finset.prod_insert hi, mul_ne_zero_iff] at hn
    rw [Finset.prod_insert hi, Finset.sum_insert hi, totalDegree_mul_of_isDomain hn.1 hn.2,
      ih hn.2]

variable (Cw : ChowCuts K σ)

include Cw in
theorem one_cut (P : Ideal (Aff K σ)) (hP : P.IsPrime) (f : Aff K σ) (hf : f ∉ P)
    (hd : 0 < affineDim P) :
    ∑ Q ∈ components (P ⊔ Ideal.span {f}), projectiveDegree Q ≤ f.totalDegree * projectiveDegree P := by
  obtain ⟨n, G, F, hG, hdeg, hF, hrel⟩ := Cw.chow P hP f hf hd
  let t := components (P ⊔ Ideal.span {f})
  have hp : ∏ i ∈ t, F i ∣ G :=
    Finset.prod_dvd_of_isRelPrime hrel fun i hi => (hF i hi).2
  apply Nat.le_of_mul_le_mul_left _ hd
  rw [Finset.mul_sum]
  calc
    _ = ∑ i ∈ t, (F i).totalDegree := Finset.sum_congr rfl fun i hi => (hF i hi).1.symm
    _ = (∏ i ∈ t, F i).totalDegree :=
      (product_degree F t (ne_zero_of_dvd_ne_zero hG hp)).symm
    _ ≤ _ := (totalDegree_le_of_dvd_of_isDomain hp hG).trans hdeg

def weight (δ : ℕ) (P : Ideal (Aff K σ)) := projectiveDegree P * δ ^ affineDim P

include Cw in
theorem one_cut_weight {δ : ℕ} (hδ : 1 ≤ δ) (P : Ideal (Aff K σ)) (hP : P.IsPrime)
    (f : Aff K σ) (hd : f.totalDegree ≤ δ) :
    ∑ Q ∈ components (P ⊔ Ideal.span {f}), weight δ Q ≤ weight δ P := by
  by_cases hf : f ∈ P
  · rw [sup_eq_left.mpr (P.span_singleton_le_iff_mem.mpr hf), components_prime P hP,
      Finset.sum_singleton]
  have hdrop := dimension_drop P hP f hf
  unfold weight
  cases he : affineDim P with
  | zero =>
    have ht : components (P ⊔ Ideal.span {f}) = ∅ := by
      exact Finset.eq_empty_iff_forall_notMem.mpr fun Q hQ => by
        have := hdrop Q hQ
        omega
    rw [ht, Finset.sum_empty]
    exact Nat.zero_le _
  | succ n =>
    exact bezout_dimension_weight hδ _ projectiveDegree affineDim
      ((one_cut Cw P hP f hf (by omega)).trans (Nat.mul_le_mul_right _ hd))
      (fun Q hQ => by have := hdrop Q hQ; omega)

/-- Every component after a cut is a component of the cut of some old
component. Distinct parents can contribute the same component. -/
theorem parent_component {I J Q : Ideal (Aff K σ)} (hq : Q ∈ components (I ⊔ J)) :
    ∃ P ∈ components I, Q ∈ components (P ⊔ J) := by
  have h : (I ⊔ J).IsMinimalPrime Q := mem_components.mp hq
  have _ := h.isPrime
  obtain ⟨hi, hj⟩ := sup_le_iff.mp h.le
  obtain ⟨P, hP, hp⟩ := Ideal.exists_minimalPrimes_le hi
  refine ⟨P, mem_components.mpr hP, mem_components.mpr ⟨⟨h.isPrime, sup_le hp hj⟩, ?_⟩⟩
  rintro T ⟨ht, hl⟩ htq
  exact h.2 ⟨ht, (sup_le_sup_right hP.le J).trans hl⟩ htq

private theorem sum_biUnion_le {α β : Type*} (t : Finset α) (u : α → Finset β)
    (f : β → ℕ) : ∑ x ∈ t.biUnion u, f x ≤ ∑ i ∈ t, ∑ x ∈ u i, f x := by
  induction t using Finset.induction_on with
  | empty => simp
  | insert i t hi ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert hi]
    refine le_trans ?_ (Nat.add_le_add_left ih (∑ x ∈ u i, f x))
    rw [← Finset.sum_union_inter]
    exact Nat.le_add_right ..

include Cw in
theorem cut_weight {δ : ℕ} (hδ : 1 ≤ δ) (I : Ideal (Aff K σ))
    (f : Aff K σ) (hd : f.totalDegree ≤ δ) :
    ∑ Q ∈ components (I ⊔ Ideal.span {f}), weight δ Q ≤
      ∑ P ∈ components I, weight δ P := by
  let u := fun P : Ideal (Aff K σ) => components (P ⊔ Ideal.span {f})
  have hsub : components (I ⊔ Ideal.span {f}) ⊆ (components I).biUnion u :=
    fun _ h => Finset.mem_biUnion.mpr (parent_component h)
  refine (Finset.sum_le_sum_of_subset hsub).trans ((sum_biUnion_le _ u _).trans ?_)
  exact Finset.sum_le_sum fun P hP => one_cut_weight Cw hδ P (mem_components.mp hP).isPrime f hd


variable [Infinite K] {δ : ℕ}

omit [Fintype σ] in
/-- Simultaneously avoid all unfinished components. The chosen equation
lies in the *linear* span, so its degree is still at most δ. -/
private theorem avoid (E : Set (Aff K σ)) (hE : ∀ f ∈ E, f.totalDegree ≤ δ)
    (t : Finset (Ideal (Aff K σ))) (ht : t.Nonempty) (hu : ∀ P ∈ t, ¬ E ⊆ P) :
    ∃ f : Aff K σ, f ≠ 0 ∧ f.totalDegree ≤ δ ∧ f ∈ Ideal.span E ∧ ∀ P ∈ t, f ∉ P := by
  let V := Submodule.span K E
  let bad : t → Submodule K V := fun P => (P.val.restrictScalars K).comap V.subtype
  have hbad (P : t) : bad P ≠ ⊤ := by
    intro he
    apply hu P.val P.property
    intro p hp
    have h : (⟨p, Submodule.subset_span hp⟩ : V) ∈ bad P := he.symm ▸ Submodule.mem_top
    exact h
  obtain ⟨f, hf⟩ := Submodule.exists_forall_notMem_of_forall_ne_top bad hbad
  have hn : ∀ P ∈ t, f.val ∉ P := fun P hP => hf ⟨P, hP⟩
  have hd : V ≤ restrictTotalDegree σ K δ :=
    Submodule.span_le.mpr fun p hp => (mem_restrictTotalDegree _ _ _).mpr (hE p hp)
  have hs : V ≤ (Ideal.span E).restrictScalars K :=
    Submodule.span_le.mpr fun _ hp => Ideal.subset_span hp
  obtain ⟨P, hP⟩ := ht
  exact ⟨f.val, fun h => hn P hP (h.symm ▸ P.zero_mem),
    (mem_restrictTotalDegree _ _ _).mp (hd f.property), hs f.property, hn⟩

include Cw in
/-- The invariant counts only the unfinished components for the dimension
bound. Finished components of *any* dimension keep their full weight. -/
theorem select_cuts (E : Set (Aff K σ)) (hδ : 1 ≤ δ) (hE : ∀ f ∈ E, f.totalDegree ≤ δ)
    (n : ℕ) (I : Ideal (Aff K σ))
    (hn : ∀ P ∈ components I, ¬ E ⊆ P → affineDim P < n) :
    ∃ t : Finset (Aff K σ), t.card ≤ n ∧
      (∀ f ∈ t, f ≠ 0 ∧ f.totalDegree ≤ δ ∧ f ∈ Ideal.span E) ∧
      (I ⊔ Ideal.span (t : Set _)).radical = (I ⊔ Ideal.span E).radical ∧
      ∑ Q ∈ components (I ⊔ Ideal.span E), weight δ Q ≤
        ∑ P ∈ components I, weight δ P := by
  induction n using Nat.strong_induction_on generalizing I with
  | h n ih =>
    let t := (components I).filter fun P : Ideal (Aff K σ) => ¬ E ⊆ P
    by_cases ht : t.Nonempty
    · obtain ⟨f, hf, hd, hmem, hav⟩ :=
        avoid E hE t ht (fun _ h => (Finset.mem_filter.mp h).2)
      obtain ⟨P, hP⟩ := ht
      obtain ⟨hp, hu⟩ := Finset.mem_filter.mp hP
      have hn0 : 0 < n := (Nat.zero_le _).trans_lt (hn P hp hu)
      let J := I ⊔ Ideal.span {f}
      have hnext : ∀ Q ∈ components J, ¬ E ⊆ Q → affineDim Q < n-1 := by
        intro Q hq huq
        obtain ⟨T, htT, hchild⟩ := parent_component hq
        have hT : T ≤ Q := le_sup_left.trans (mem_components.mp hchild).le
        have huT : ¬ E ⊆ T := fun h => huq (fun _ hx => hT (h hx))
        have hnt := hn T htT huT
        have hdrop := dimension_drop T (mem_components.mp htT).isPrime f
          (hav T (Finset.mem_filter.mpr ⟨htT, huT⟩)) Q hchild
        omega
      obtain ⟨u, hcard, hgood, hrad, hcost⟩ := ih (n-1) (by omega) J hnext
      have he : J ⊔ Ideal.span E = I ⊔ Ideal.span E := by
        unfold J
        rw [sup_assoc, sup_eq_right.mpr
          ((Ideal.span E).span_singleton_le_iff_mem.mpr hmem)]
      rw [he] at hrad hcost
      refine ⟨insert f u, (Finset.card_insert_le ..).trans (by omega), ?_, ?_,
        hcost.trans (cut_weight Cw hδ I f hd)⟩
      · intro g hg
        rcases Finset.mem_insert.mp hg with rfl | h
        · exact ⟨hf, hd, hmem⟩
        exact hgood g h
      · rw [Finset.coe_insert, Ideal.span_insert, ← sup_assoc]
        exact hrad
    · have hle : Ideal.span E ≤ I.radical := by
        rw [← Ideal.sInf_minimalPrimes]
        refine le_sInf fun P hp => Ideal.span_le.mpr ?_
        by_contra hu
        exact ht ⟨P, Finset.mem_filter.mpr ⟨mem_components.mpr hp, hu⟩⟩
      have he : (I ⊔ Ideal.span E).radical = I.radical :=
        le_antisymm (Ideal.radical_le_radical_iff.mpr (sup_le Ideal.le_radical hle))
          (Ideal.radical_mono le_sup_left)
      have hc : components (I ⊔ Ideal.span E) = components I := by
        ext Q
        rw [mem_components, mem_components, ← Ideal.radical_minimalPrimes, he,
          Ideal.radical_minimalPrimes]
      exact ⟨∅, by simp, by simp, by simp [he], by rw [hc]⟩

end Cutting


/-! ## Prime products and localization -/

section Products

variable {T : Type*} [CommRing T]

/-- A product certificate in the ambient ring, before taking any radical
or passing to the point. Repeated primes can be grouped into one factor. -/
def PrimeProduct (I : Ideal T) (B : ℕ) : Prop :=
  ∃ (t : Finset (Ideal T)) (w : Ideal T → ℕ),
    (∀ P ∈ t, P.IsPrime ∧ I ≤ P) ∧ (∏ P ∈ t, P ^ w P) ≤ I ∧ (∑ P ∈ t, w P) ≤ B

theorem PrimeProduct.power {I : Ideal T} {B N : ℕ} (h : PrimeProduct I B) (hN : B ≤ N) :
    I.radical ^ N ≤ I := by
  obtain ⟨t, w, hp, hprod, hw⟩ := h
  refine (Ideal.pow_le_pow_right (hw.trans hN)).trans (le_trans ?_ hprod)
  rw [← Finset.prod_pow_eq_pow_sum]
  exact Finset.prod_le_prod fun P hP =>
    Ideal.pow_right_mono ((hp P hP).1.radical_le_iff.mpr (hp P hP).2) _

/-- A single exponent works simultaneously in all localizations, in
particular the stalks at all primes, including nonclosed points. -/
theorem local_power {I : Ideal T} {N : ℕ} (h : I.radical ^ N ≤ I)
    (S : Submonoid T) {B : Type*} [CommRing B] [Algebra T B] [IsLocalization S B]
    (f : B) (hf : f ∈ (I.map (algebraMap T B)).radical) :
    f ^ N ∈ I.map (algebraMap T B) := by
  have hm := Ideal.map_mono (f := algebraMap T B) h
  rw [Ideal.map_pow, IsLocalization.map_radical S B] at hm
  exact hm (Ideal.pow_mem_pow hf N)

theorem descend_power {B : Type*} [CommRing B] (φ : T →+* B)
    (hs : Function.Surjective φ) (I : Ideal B) {N : ℕ}
    (h : (I.comap φ).radical ^ N ≤ I.comap φ) : I.radical ^ N ≤ I := by
  have hm := Ideal.map_mono (f := φ) h
  rw [Ideal.map_pow, ← Ideal.comap_radical, Ideal.map_comap_of_surjective _ hs,
    Ideal.map_comap_of_surjective _ hs] at hm
  exact hm

end Products

section Effective

variable {K σ : Type} [Field K] [Fintype σ]

/-- The algebraic Bézout theorem (Kollár, Thm. 1.1), in the
prime plus principal case. The statement is for arbitrary primes and lists.
It does not mention the incidence, the graph or its radical. -/
def AlgebraicBezout (deg : Ideal (Aff K σ) → ℕ) : Prop :=
  ∀ (P : Ideal (Aff K σ)), P.IsPrime → ∀ t : Finset (Aff K σ), (∀ f ∈ t, f ≠ 0) →
    PrimeProduct (P ⊔ Ideal.span (t : Set _))
      (Fintype.card σ * deg P * ∏ f ∈ t, max 1 f.totalDegree)

/-- The last cut costs a factor of δ in the exponent only. Already at
dimension zero every remaining unwanted point disappears on this cut. -/
theorem effective_cuts [Infinite K] (Cw : ChowCuts K σ) (bezout : AlgebraicBezout (K := K) (σ := σ) projectiveDegree)
    (P : Ideal (Aff K σ)) (hp : P.IsPrime) (E : Set (Aff K σ))
    {δ : ℕ} (hδ : 1 ≤ δ) (hE : ∀ f ∈ E, f.totalDegree ≤ δ) :
    (∑ Q ∈ components (P ⊔ Ideal.span E), projectiveDegree Q) ≤ projectiveDegree P * δ ^ affineDim P ∧
    (P ⊔ Ideal.span E).radical ^ (Fintype.card σ * δ * (projectiveDegree P * δ ^ affineDim P)) ≤
      P ⊔ Ideal.span E := by
  obtain ⟨t, hcard, ht, he, hw⟩ :=
    select_cuts Cw E hδ hE (affineDim P+1) P (by
      rw [components_prime P hp]
      intro Q hQ _
      rw [Finset.mem_singleton.mp hQ]
      exact Nat.lt_succ_self _)
  rw [components_prime P hp, Finset.sum_singleton] at hw
  constructor
  · refine le_trans (Finset.sum_le_sum ?_) hw
    intro Q _
    exact Nat.le_mul_of_pos_right _ (Nat.pow_pos (by omega))
  have hsmall : Ideal.span (t : Set _) ≤ Ideal.span E :=
    Ideal.span_le.mpr fun f hf => (ht f hf).2.2
  have hb := bezout P hp t fun f hf => (ht f hf).1
  have hprod : (∏ f ∈ t, max 1 f.totalDegree) ≤ δ ^ (affineDim P+1) := by
    calc
      _ ≤ ∏ _ ∈ t, δ := Finset.prod_le_prod fun f hf => max_le hδ (ht f hf).2.1
      _ = δ ^ t.card := Finset.prod_const _
      _ ≤ _ := Nat.pow_le_pow_right hδ hcard
  rw [← he]
  refine le_trans (hb.power ?_) (sup_le_sup_left hsmall P)
  refine (Nat.mul_le_mul_left _ hprod).trans ?_
  rw [pow_succ]
  exact le_of_eq (by ring)

end Effective

section Radical

variable {K : Type} [Field K] [Infinite K]

/-- The two classical intersection inputs, for arbitrary prime ideals in the
ambient polynomial ring. No assumption on the degree of the graph itself. -/
structure GraphGeometry (K : Type) [Field K] (m s D : ℕ) : Prop extends
    ChowCuts K (GraphVars m s D) where
  bezout : AlgebraicBezout (K := K) (σ := GraphVars m s D) projectiveDegree

/-- §3. Uniformly in the linear system and the number of equations. The
first inequality sums the degrees of the distinct minimal primes in the
graph. The radical power inclusions hold in both coordinate rings.
The final assertion is the elementwise bound after arbitrary localization. -/
theorem lemma_radical (G : GraphGeometry K m s D) (hD : 1 ≤ D)
    (E : Set (Bi K m s)) (hE : ∀ p ∈ E, Bidegree p D (d+1)) :
    (∑ Q ∈ components (graphIdeal D E), projectiveDegree Q) ≤ R m s d D ∧
    (graphIdeal D E).radical ^ radicalExponent m s d D ≤ graphIdeal D E ∧
    (Ideal.span E).radical ^ radicalExponent m s d D ≤ Ideal.span E ∧
    ∀ (S : Submonoid (Bi K m s)) {B : Type} [CommRing B] [Algebra (Bi K m s) B]
      [IsLocalization S B] (f : B),
      f ∈ ((Ideal.span E).map (algebraMap (Bi K m s) B)).radical →
      f ^ (q m s D * l d * R m s d D) ∈ (Ideal.span E).map (algebraMap (Bi K m s) B) := by
  have hc := effective_cuts G.toChowCuts G.bezout _ (RingHom.ker_isPrime (graphMap K m s D))
    (liftEquation D '' E) (δ := l d) (by unfold l; omega) (by
      rintro _ ⟨p, hp, rfl⟩
      exact (graph_lift p (hE p hp)).2)
  rw [← graphIdeal_eq E hD hE, graph_dimension hD, graph_count] at hc
  have hle := Nat.mul_le_mul_right (l d ^ (m+s)) (graph_degree_le K hD m s)
  have hg : (graphIdeal D E).radical ^ radicalExponent m s d D ≤ graphIdeal D E :=
    (Ideal.pow_le_pow_right (Nat.mul_le_mul_left (q m s D * l d) hle)).trans hc.2
  have hi : (Ideal.span E).radical ^ radicalExponent m s d D ≤ Ideal.span E :=
    descend_power (graphMap K m s D) (graph_surjective hD) (Ideal.span E) hg
  refine ⟨hc.1.trans hle, hg, hi, ?_⟩
  intro S B _ _ _ f
  exact local_power hi S f

end Radical


/-! ## Marked-point form for the arc argument -/

section Marked

variable {K σ T : Type} [Field K] [Fintype σ] [CommRing T]

/-- A product of denominators avoids the marked prime and clears all
components away from it. No equidimensionality hypothesis is used. -/
theorem clear_away (I p : Ideal (Aff K σ)) (hp : p.IsPrime) (f : Aff K σ)
    (hf : ∀ Q ∈ components I, Q ≤ p → f ∈ Q) :
    ∃ u ∉ p, u*f ∈ I.radical := by
  have h (Q : Ideal (Aff K σ)) : ∃ u ∉ p, Q ∈ components I → u*f ∈ Q := by
    by_cases hQ : Q ≤ p
    · exact ⟨1, hp.one_notMem, fun h => Q.mul_mem_left _ (hf Q h hQ)⟩
    obtain ⟨u, hu, hn⟩ := Set.not_subset.mp (show ¬ ((Q : Set (Aff K σ)) ⊆ (p : Set (Aff K σ))) from fun h => hQ (fun _ hx => h hx))
    exact ⟨u, hn, fun _ => Q.mul_mem_right _ hu⟩
  choose g hg hm using h
  refine ⟨∏ Q ∈ components I, g Q, ?_, ?_⟩
  · intro hprod
    obtain ⟨Q, _, hQ⟩ := hp.prod_mem_iff.mp hprod
    exact hg Q hQ
  · rw [← Ideal.sInf_minimalPrimes, Ideal.mem_sInf]
    intro Q hQ
    have hmem := mem_components.mpr hQ
    rw [← Finset.prod_erase_mul _ g hmem, mul_assoc]
    exact Q.mul_mem_left _ (hm Q hmem)

/-- The jet may have zero divisors. Only elements outside the marked
prime need to specialize to units. -/
theorem jet_power (I p : Ideal (Aff K σ)) (hp : p.IsPrime) (f : Aff K σ)
    (hf : ∀ Q ∈ components I, Q ≤ p → f ∈ Q)
    {N : ℕ} (hN : I.radical ^ N ≤ I)
    (φ : Aff K σ →+* T) (hφ : I ≤ RingHom.ker φ) (hu : ∀ u ∉ p, IsUnit (φ u)) :
    (φ f)^N = 0 := by
  obtain ⟨u, hup, hμ⟩ := clear_away I p hp f hf
  have hz := RingHom.mem_ker.mp (hφ (hN (Ideal.pow_mem_pow hμ N)))
  rw [map_pow, map_mul, mul_pow] at hz
  exact ((hu u hup).pow N).mul_right_eq_zero.mp hz

/-- Direct handoff to §4. Choose a polynomial vanishing on the graph
components through p. Evaluating along a jet of the original pencil kills
its q·l·R-th power. The degree budget can be restricted to those components. -/
theorem incidence_jet [Infinite K] {e₀ : ℕ} (P : Presentation K m s a d A e₀ e)
    (M : Fin s → SquareForms K a d) (he : e₀ ≤ e)
    (G : GraphGeometry K m s (D_e A a d e))
    (φ : Bi K m s →+* T) (hφ : LargeVanish P M φ)
    (p : Ideal (GraphRing K m s (D_e A a d e))) (hp : p.IsPrime)
    (hu : ∀ u ∉ p, IsUnit (φ (graphMap K m s (D_e A a d e) u))) :
    let D := D_e A a d e
    let through := (components (graphIdeal D (equations P M))).filter (fun Q => Q ≤ p)
    (∑ Q ∈ through, projectiveDegree Q) ≤ R m s d D ∧
    ∀ f : GraphRing K m s D, (∀ Q ∈ through, f ∈ Q) →
      φ (graphMap K m s D f) ^ radicalExponent m s d D = 0 := by
  intro D through
  obtain ⟨hdeg, hpow, _⟩ := lemma_radical G (degree_growth A a d e).1
    (equations P M) (equations_bound P M)
  refine ⟨(Finset.sum_le_sum_of_subset (Finset.filter_subset ..)).trans hdeg, ?_⟩
  intro f hf
  have hk : Ideal.span (equations P M) ≤ RingHom.ker φ := Ideal.span_le.mpr
    fun g hg => RingHom.mem_ker.mpr ((equations_base_change P M he φ).mpr hφ g hg)
  exact jet_power _ p hp f (fun Q hQ h => hf Q (Finset.mem_filter.mpr ⟨hQ, h⟩)) hpow
    (φ.comp (graphMap K m s D)) (fun _ h => hk h) hu

end Marked


/-! ## Width and specialization of the pencil -/

section Width

variable {K T : Type} [Field K] [CommRing T] [Algebra K T]

abbrev CoeffIndex (a d e : ℕ) := Fin (2*d) × Fin (2*d) × Sym (Fin (a+1)) e

def entryCoeff (M : SquareForms T a d) (e : ℕ) (i : CoeffIndex a d e) : T :=
  (M i.1 i.2.1).coeff (Sym.equivNatSum _ e i.2.2).val

def width (K : Type) [Field K] [Algebra K T] (M : SquareForms T a d) (e : ℕ) :=
  Module.finrank K (Submodule.span K (Set.range (entryCoeff M e)))

/-- In particular, restriction of one fixed matrix to thickenings of
arbitrary orders has a uniform width bound, independent of the test ring. -/
theorem width_bound (M : SquareForms T a d) (e : ℕ) :
    width K M e ≤ (2*d)^2 * (e+a).choose a := by
  refine (finrank_range_le_card (R := K) (entryCoeff M e)).trans ?_
  have h : (a+1+e-1).choose e = (e+a).choose a := by
    rw [show a+1+e-1 = e+a by omega]
    exact Nat.choose_symm_of_eq_add (by omega)
  simp only [CoeffIndex, Fintype.card_prod, Fintype.card_fin, Sym.card_sym_eq_choose, h,
    sq, mul_assoc, le_refl]

def Expands (M : SquareForms T a d) (u : Fin s → T) (F : Fin s → SquareForms K a d) :=
  ∀ i j, M i j = ∑ t, C (u t) * map (algebraMap K T) (F t i j)

/-- The dimension of the span is a lower bound for every such expansion. -/
theorem width_min {M : SquareForms T a d} {u : Fin s → T} {F : Fin s → SquareForms K a d}
    (h : Expands M u F) (e : ℕ) : width K M e ≤ s := by
  have _ : Module.Finite K (Submodule.span K (Set.range u)) :=
    Module.Finite.span_of_finite K (Set.finite_range u)
  refine le_trans (Submodule.finrank_mono (t := Submodule.span K (Set.range u)) ?_)
    ((finrank_range_le_card (R := K) u).trans_eq (Fintype.card_fin _))
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨i, rfl⟩
  rw [SetLike.mem_coe, entryCoeff, h, coeff_sum]
  refine Submodule.sum_mem _ fun t _ => ?_
  rw [coeff_C_mul, coeff_map, mul_comm, ← Algebra.smul_def]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨t, rfl⟩)

/-- Choose a basis after seeing the jet. All entries share the same
coefficient basis, and every matrix over the ground field has degree e. -/
theorem width_attained (M : SquareForms T a d) (hm : ∀ i j, (M i j).IsHomogeneous e) :
    ∃ (u : Fin (width K M e) → T) (F : Fin (width K M e) → SquareForms K a d),
      Expands M u F ∧ ∀ t i j, (F t i j).IsHomogeneous e := by
  let V := Submodule.span K (Set.range (entryCoeff M e))
  have _ : Module.Finite K V := Module.Finite.span_of_finite K (Set.finite_range _)
  let b : Module.Basis (Fin (width K M e)) K V := Module.finBasis K V
  have hc (i j : Fin (2*d)) (v : Fin (a+1) →₀ ℕ) : (M i j).coeff v ∈ V := by
    by_cases hv : v.degree = e
    · let w := (Sym.equivNatSum _ e).symm ⟨v, hv⟩
      exact Submodule.subset_span ⟨(i,j,w), by simp [entryCoeff, w]⟩
    · rw [(hm i j).coeff_eq_zero hv]
      exact V.zero_mem
  let cv (i j : Fin (2*d)) (v : Fin (a+1) →₀ ℕ) : V := ⟨_, hc i j v⟩
  let F (t : Fin (width K M e)) : SquareForms K a d := Matrix.of fun i j =>
    ∑ v ∈ (M i j).support, monomial v (b.repr (cv i j v) t)
  refine ⟨fun t => (b t).val, F, ?_, ?_⟩
  · intro i j
    ext v
    rw [coeff_sum]
    have ht (t : Fin (width K M e)) : (F t i j).coeff v = b.repr (cv i j v) t := by
      simp only [F, Matrix.of_apply, coeff_sum, coeff_monomial, Finset.sum_ite_eq']
      split
      · rfl
      · rename_i hv
        have hz : cv i j v = 0 := Subtype.ext (notMem_support_iff.mp hv)
        simp [hz]
    simp only [coeff_C_mul, coeff_map, ht]
    have h := congrArg V.subtype (b.sum_repr (cv i j v))
    simp only [map_sum, map_smul, Submodule.subtype_apply, Algebra.smul_def] at h
    simpa only [mul_comm] using h.symm
  · intro t i j
    exact IsHomogeneous.sum _ _ _ fun v hv =>
      isHomogeneous_monomial _ (by
        rw [Finsupp.degree_eq_weight_one]
        exact hm i j (mem_support_iff.mp hv))

/-- Evaluation of the universal pencil really recovers the chosen jet. -/
theorem specialize_pencil {M : SquareForms T a d} {u : Fin s → T}
    {F : Fin s → SquareForms K a d} (h : Expands M u F)
    (x : Fin m → T) (i j : Fin (2*d)) :
    map (eval₂Hom (eval₂Hom (algebraMap K T) x) u)
      (pencilEntry m (fun t => F t i j)) = M i j := by
  rw [h, pencilEntry, map_sum]
  refine Finset.sum_congr rfl fun t _ => ?_
  have he : (eval₂Hom (eval₂Hom (algebraMap K T) x) u).comp (C.comp C) = algebraMap K T := by
    ext k
    simp
  rw [map_mul, map_C, eval₂Hom_X', map_map, he]

end Width

section Restriction

variable {K T Z : Type} [Field K] [CommRing T] [AddCommGroup Z] [Module T Z] {e₀ : ℕ}

/-- The specialization is taken as a polynomial identity before passing
to sections. The kernel equality is the base-change input for the ideal
sheaf. No reduction to field-valued points occurs. -/
theorem section_test (P : Presentation K m s a d A e₀ e)
    (M : Fin s → SquareForms K a d) (he : e₀ ≤ e) (φ : Bi K m s →+* T)
    (hb : ∀ f ∈ P.base, φ (C f) = 0)
    (res : (Row a d e → T) →ₗ[T] Z) (hres : LinearMap.ker res = columns ((P.G.map C).map φ)) :
    (∀ p ∈ equations P M, φ p = 0) ↔
    ∀ z : Selection d, res (fun i => (map φ (largeMinor m M z)).coeff
      (Sym.equivNatSum _ _ i).val) = 0 := by
  rw [equations_base_change P M he φ, LargeVanish, and_iff_right hb]
  simp only [← LinearMap.mem_ker, hres, coeff_map, minorColumn, Function.comp_def]

end Restriction

end Proofs.SparseCycleMatrices.SM_A1
