import Proofs.SparseCycleMatrices.SM_A1_ImageBundleAndDegreeBounds
import Proofs.SparseCycleMatrices.SM_A2_OneStepTwistPrymAndEll
import Proofs.ArithSpecRanks.AS_G2_SpreadingOutAndRHC

noncomputable section
open MvPolynomial Filter Asymptotics
open Proofs.SparseCycleMatrices.SM_A1 Proofs.SparseCycleMatrices.SM_A2
open Proofs.ArithSpecRanks
open scoped Classical Matrix TensorProduct ENNReal

namespace Proofs.SparseCycleMatrices.SM_G1

set_option maxHeartbeats 1000000
variable {m b a d A e₀ e s N h c r t : ℕ}

/-! # Paper J, §§1, 5 and 6

The test uses actual polynomial matrices and the width of their coefficients.
The geometric hypotheses (trace, full systems, K-theory, Chow data, traits
and spreading) are interfaces. In particular no Hodge conjecture is assumed
as a theorem. Arithmetic cutting starts at the cone, never at ambient space.
-/

def cost (e s : ℕ) : ℝ := s + Real.log ((e : ℝ) + 2)

theorem threshold_bound (m b a d A : ℕ) :
    ∃ C : ℕ, 1 < C ∧ ∀ e s, threshold m b a d A e s ≤ C * (e+2)^C * C^s := by
  obtain ⟨n, hn⟩ := threshold_controlled m b a d A
  let C : ℕ := 2^n + 2
  refine ⟨C, (by decide : 1 < 2).trans_le (Nat.le_add_left _ _), fun e s => ?_⟩
  let j := Nat.log 2 (e+2)
  have hj : 2^j ≤ e+2 := Nat.pow_log_le_self _ (by omega)
  have he : e ≤ 2^(j+1+s) := by
    have h : e+2 < 2^(j+1) := Nat.lt_pow_succ_log_self (by decide) _
    exact (by omega : e ≤ 2^(j+1)).trans (Nat.pow_le_pow_right (by decide) (by omega))
  refine (hn _ (by omega) _ _ he (by omega)).trans ?_
  rw [mul_add, pow_add, mul_add, mul_one, pow_add, mul_comm n j, pow_mul, pow_mul,
    mul_comm _ (2^n)]
  have hnC : n ≤ C := (Nat.lt_two_pow_self (n := n)).le.trans (by unfold C; omega)
  have hC : 2^n ≤ C := by unfold C; omega
  exact Nat.mul_le_mul (Nat.mul_le_mul hC ((Nat.pow_le_pow_left hj _).trans
    (Nat.pow_le_pow_right (by omega) hnC))) (Nat.pow_le_pow_left hC _)

theorem log_bound {C : ℕ} (hC : 1 < C) (hN : 1 < N)
    (h : N ≤ C * (e+2)^C * C^s) :
    Real.log N ≤ (3 * C : ℝ) * cost e s := by
  have hC' : (1 : ℝ) < C := by exact_mod_cast hC
  have hp : 0 < (C : ℝ) := by linarith
  have hN' : (1 : ℝ) < N := by exact_mod_cast hN
  have hl := Real.log_le_log (by linarith : 0 < (N : ℝ)) (Nat.cast_le.mpr h)
  push_cast at hl
  rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity)
    (by positivity), Real.log_pow, Real.log_pow] at hl
  have he : 1/2 ≤ Real.log ((e : ℝ)+2) :=
    (by linarith [Real.log_two_gt_d9] : 1/2 ≤ Real.log 2).trans
      (Real.log_le_log (by norm_num) (by simp))
  have hc := Real.log_le_self hp.le
  unfold cost
  nlinarith [mul_le_mul_of_nonneg_left hc (Nat.cast_nonneg (α := ℝ) s),
    mul_le_mul_of_nonneg_left he hp.le, mul_nonneg (Nat.cast_nonneg (α := ℝ) s) hp.le]

def Sublog (B : ℕ → ℝ≥0∞) :=
  liminf (fun N : ℕ => B N / ENNReal.ofReal (Real.log N)) atTop = 0

theorem bounded_sublog {B : ℕ → ℝ≥0∞} (hb : ∃ L : ℝ, ∀ N ≥ 1, B N ≤ ENNReal.ofReal L) :
    Sublog B := by
  obtain ⟨L, hL⟩ := hb
  have ht : Tendsto (fun N : ℕ => Real.log N) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hu := (tendsto_const_nhds (x := L)).div_atTop ht
  have hz : Tendsto (fun N : ℕ => ENNReal.ofReal (L / Real.log N)) atTop (nhds 0) := by
    simpa using (ENNReal.tendsto_ofReal hu)
  apply Tendsto.liminf_eq
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hz
    (Eventually.of_forall fun i => bot_le) ?_
  filter_upwards [eventually_ge_atTop 1, ht.eventually (eventually_gt_atTop 0)] with i hi hl
  rw [ENNReal.ofReal_div_of_pos hl]
  exact ENNReal.div_le_div_right (hL i hi) _

/-- Fixed linear coordinates, with the centre and the frequencies chosen before any jet. -/
structure Arc (m b : ℕ) where
  z : Fin b → Fin m → ℂ
  centre : Fin b → ℂ
  lam : Fin b → ℂ
  independent : LinearIndependent ℚ lam

section Jets
variable {H Y : Type} [CommRing H] [Algebra ℚ H] [AddCommGroup Y] [Module ℚ Y]

/-- Restriction of forms in large-minor degree. The local ring, the section
module and the restriction map may all vary with the order. -/
structure Jet (H : Type) (m a d : ℕ) where
  T : Type
  [ring : CommRing T]
  [alg : Algebra ℂ T]
  [localRing : IsLocalRing T]
  Z : ℕ → Type
  [group : ∀ e, AddCommGroup (Z e)]
  [modZ : ∀ e, Module T (Z e)]
  res : ∀ e, (Row a d e → T) →ₗ[T] Z e
  x : Fin m → T
  π : Series →ₐ[ℂ] T
  points : Set (Fin (a+1) → IsLocalRing.ResidueField T)
  ch : ℕ → SquareForms T a d → H

attribute [instance] Jet.ring Jet.alg Jet.localRing Jet.group Jet.modZ

variable (J : Jet H m a d)

def Jet.Valid (e₀ e : ℕ) (M : SquareForms J.T a d) : Prop :=
  e₀ ≤ e ∧ (∀ i j, (M i j).IsHomogeneous e) ∧ LargeOnJet M e (J.res e) ∧
    SmallOnCentre M J.points

def Jet.Rep (e₀ : ℕ) (pol β : H) (u : ℚ) (e : ℕ) (M : SquareForms J.T a d) : Prop :=
  J.Valid e₀ e M ∧ u ≠ 0 ∧ ∃ v : ℚ, β = u • J.ch e M + v • pol

def Jet.minimum (e₀ : ℕ) (pol β : H) : ℝ≥0∞ :=
  ⨅ (u : ℚ) (e : ℕ) (M : SquareForms J.T a d) (_ : J.Rep e₀ pol β u e M),
    ENNReal.ofReal (cost e (width ℂ M e))

theorem Jet.minimum_le {pol β : H} {u : ℚ} {M : SquareForms J.T a d}
    (hM : J.Rep e₀ pol β u e M) :
    J.minimum e₀ pol β ≤ ENNReal.ofReal (cost e (width ℂ M e)) :=
  iInf_le_of_le u (iInf_le_of_le e (iInf_le_of_le M (iInf_le_of_le hM le_rfl)))

/-- A nonempty feasible set really has a minimum. Below any one
feasible cost there are finitely many degree-width pairs, even though
the coefficient spaces and the scalars can vary. -/
theorem Jet.minimum_attained {pol β : H} {u : ℚ} {M : SquareForms J.T a d}
    (hM : J.Rep e₀ pol β u e M) :
    ∃ v n M', J.Rep e₀ pol β v n M' ∧
      J.minimum e₀ pol β = ENNReal.ofReal (cost n (width ℂ M' n)) := by
  let b := cost e (width ℂ M e)
  let feasible (p : ℕ × ℕ) := ∃ v M', J.Rep e₀ pol β v p.1 M' ∧ width ℂ M' p.1 = p.2
  let box := (Finset.range (⌈Real.exp b⌉₊ + 1) ×ˢ Finset.range (⌈b⌉₊ + 1)).filter feasible
  have mem {n s : ℕ} (h : cost n s ≤ b) (hf : feasible (n,s)) : (n,s) ∈ box := by
    have hl : 0 ≤ Real.log ((n : ℝ)+2) := Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) n])
    have hn : (n : ℝ)+2 ≤ Real.exp b := (Real.log_le_iff_le_exp (by positivity)).mp
      ((le_add_of_nonneg_left (Nat.cast_nonneg (α := ℝ) s)).trans h)
    have he : n ≤ ⌈Real.exp b⌉₊ := Nat.cast_le (α := ℝ) |>.mp
      ((by linarith : (n : ℝ) ≤ Real.exp b).trans (Nat.le_ceil _))
    have hs : s ≤ ⌈b⌉₊ := (Nat.cast_le (α := ℝ)).mp
      (((le_add_of_nonneg_right hl).trans h).trans (Nat.le_ceil _))
    exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
      ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le he),Finset.mem_range.mpr (Nat.lt_succ_of_le hs)⟩,hf⟩
  have h0 : (e,width ℂ M e) ∈ box := mem le_rfl ⟨u,M,hM,rfl⟩
  obtain ⟨⟨n,s⟩,hp,hmin⟩ := Finset.exists_min_image box (fun p => cost p.1 p.2) ⟨_,h0⟩
  obtain ⟨v,M',hr,hw⟩ := (Finset.mem_filter.mp hp).2
  refine ⟨v,n,M',hr,le_antisymm (J.minimum_le hr) ?_⟩
  change width ℂ M' n = s at hw
  rw [hw]
  refine le_iInf fun v' => le_iInf fun j => le_iInf fun Z => le_iInf fun hZ =>
    ENNReal.ofReal_le_ofReal ?_
  rcases le_total (cost j (width ℂ Z j)) b with h|h
  · exact hmin _ (mem h ⟨v',Z,hZ,rfl⟩)
  exact (hmin _ h0).trans h

theorem Jet.minimum_empty {pol β : H} (h : ∀ v n M, ¬J.Rep e₀ pol β v n M) :
    J.minimum e₀ pol β = ⊤ :=
  top_unique (le_iInf fun v => le_iInf fun n => le_iInf fun M => le_iInf fun hM =>
    (h v n M hM).elim)

/-- In transported cohomology only a flat character can be traced as
identical sheets. In a representation its flatness follows from u ≠ 0. -/
theorem flat_character {W : Submodule ℚ H} {β pol χ : H} {u v : ℚ}
    (hβ : β ∈ W) (hp : pol ∈ W) (hu : u ≠ 0) (h : β = u • χ + v • pol) : χ ∈ W := by
  have hm := W.sub_mem hβ (W.smul_mem v hp)
  rw [h,add_sub_cancel_right] at hm
  simpa only [inv_smul_smul₀ hu] using W.smul_mem u⁻¹ hm

/-- The algebraic geometry used by the finite test, uniform in the entire
pencil and the represented class. The shift is in the chosen linear coordinates. -/
structure Incidence (A e₀ N : ℕ) (z : Fin b → Fin m → ℂ) (shift : Fin b → ℂ)
    (cl : Y →ₗ[ℚ] H) (flat : Submodule ℚ H) where
  onto : Function.Surjective J.π
  ker : ∀ g, J.π g = 0 ↔ PowerSeries.X ^ N ∣ g
  P : ∀ s e, Presentation ℂ m s a d A e₀ e
  base : ∀ s e, e₀ ≤ e → ∀ f ∈ (P s e).base, eval₂Hom (algebraMap ℂ J.T) J.x f = 0
  sections : ∀ s e, e₀ ≤ e → LinearMap.ker (J.res e) =
    columns ((P s e).G.map (eval₂Hom (algebraMap ℂ J.T) J.x))
  geometry : ∀ s D, 1 ≤ D → GraphGeometry ℂ m s D
  proj : ∀ s D, 1 ≤ D → LinearProjection (GraphVars m s D) b
  trace : ∀ s e, e₀ ≤ e → ∀ M, SmallOnCentre M J.points →
    DominantPencil M (P s e) J.x z shift → J.ch e M ∈ flat →
    ∃ (n : ℕ) (_ : 0 < n) (sheet : Fin n → H) (y : Y),
      (∀ j, sheet j = J.ch e M) ∧ cl y = ∑ j, sheet j

/-- Extend the trace law by the zero cycle off the flat subspace. This
lets the unmodified one-step test operate on a total character function. -/
theorem Incidence.sheets {z : Fin b → Fin m → ℂ} {shift : Fin b → ℂ}
    {cl : Y →ₗ[ℚ] H} {flat : Submodule ℚ H}
    (I : Incidence J A e₀ N z shift cl flat) (s e : ℕ) (he : e₀ ≤ e) :
    SheetTrace (I.P s e) J.x z shift J.points
      (fun M => if J.ch e M ∈ flat then J.ch e M else 0) cl := by
  intro M small dom
  by_cases h : J.ch e M ∈ flat
  · simpa only [ite_eq_left h] using I.trace s e he M small dom h
  exact ⟨1,one_pos,fun _ => 0,0,fun _ => (ite_eq_right h).symm,by simp⟩

structure Family (H Y : Type) [CommRing H] [Algebra ℚ H] [AddCommGroup Y] [Module ℚ Y]
    (m b a d A e₀ : ℕ) where
  hm : 0 < m
  hd : 0 < d
  cutoff : 1 ≤ e₀
  arc : Arc m b
  cl : Y →ₗ[ℚ] H
  flat : Submodule ℚ H
  clFlat : LinearMap.range cl ≤ flat
  pol : H
  polarization : pol ∈ LinearMap.range cl
  jet : ℕ → ℕ → Jet H m a d
  inc : ∀ h N, 0 < h → 0 < N →
    Incidence (jet h N) A e₀ N arc.z (fun j => arc.centre j - 1) cl flat
  along : ∀ h N (hh : 0 < h), 0 < N → ∀ j,
    let J := jet h N
    (∑ i, algebraMap ℂ J.T (arc.z j i) * J.x i) - algebraMap ℂ J.T (arc.centre j - 1) =
      J.π (PowerSeries.expand h hh.ne' (wave (arc.lam j)))

variable (F : Family H Y m b a d A e₀)

def Family.B (β : H) (N : ℕ) := (F.jet 1 N).minimum e₀ F.pol β

theorem one_step {β : H} {u : ℚ} (hβ : β ∈ F.flat) (hh : 0 < h) (hN : 0 < N)
    {M : SquareForms (F.jet h N).T a d} (hM : (F.jet h N).Rep e₀ F.pol β u e M)
    (large : h * threshold m b a d A e (width ℂ M e) < N) :
    β ∈ LinearMap.range F.cl := by
  let I := F.inc h N hh hN
  obtain ⟨⟨he, hom, hl, hs⟩, hu, v, hv⟩ := hM
  have hD := (degree_growth A a d e).1
  exact (prop_onestep M F.hm hh hom (I.P _ e) he (I.geometry _ _ hD) (I.proj _ _ hD)
    _ (I.base _ _ he) _ (I.sections _ _ he) hl _ _ _ F.arc.independent _ (fun g => (I.ker g).mp)
    (F.along h N hh hN) _ hs _ _ (I.sheets _ _ _ he) _ β F.polarization
    ⟨u,v,hu,by simpa only [ite_eq_left (flat_character hβ (F.clFlat F.polarization) hu hv)] using hv⟩
    (by simpa only [threshold, radicalExponent, mul_assoc] using large)).2.2

theorem polynomial_arc {pol β : H} {u : ℚ} (hm : 0 < m) {E S : ℕ}
    {M : SquareForms J.T a d} (hM : J.Rep e₀ pol β u e M)
    (z : Fin b → Fin m → ℂ) (centre : Fin b → ℂ) (cl : Y →ₗ[ℚ] H)
    (hp : pol ∈ LinearMap.range cl) (flat : Submodule ℚ H) (hβ : β ∈ flat) (hpol : pol ∈ flat)
    (I : Incidence J A e₀ N z centre cl flat)
    (he : e ≤ E) (hs : width ℂ M e ≤ S)
    (hy : ∀ j, (∑ i, algebraMap ℂ J.T (z j i) * J.x i) - algebraMap ℂ J.T (centre j) =
      J.π (PowerSeries.X ^ ((R m S d (D_e A a d E)+1)^j.val)))
    (hN : radicalExponent m (width ℂ M e) d (D_e A a d e) *
      ((R m S d (D_e A a d E)+1)^b-1) < N) : β ∈ LinearMap.range cl := by
  obtain ⟨⟨he₀, hom, hl, small⟩, hu, v, hv⟩ := hM
  have hD := (degree_growth A a d e).1
  obtain ⟨_, dom⟩ := finite_test M hm hom (I.P _ e) he₀ (I.geometry _ _ hD) (I.proj _ _ hD)
    _ (I.base _ _ he₀) _ (I.sections _ _ he₀) hl z centre _ (fun g => (I.ker g).mp) _ hy
    (budget_contact m b a d A he hs) hN
  obtain ⟨n, hn, sheet, γ, hc, hγ⟩ := I.trace _ _ he₀ M small dom (flat_character hβ hpol hu hv)
  simp only [hc, Finset.sum_const, Finset.card_univ, Fintype.card_fin] at hγ
  obtain ⟨δ, hδ⟩ := hp
  refine ⟨u • ((n : ℚ)⁻¹ • γ) + v • δ, ?_⟩
  rw [map_add, map_smul, map_smul, map_smul, hγ, hδ, ← Nat.cast_smul_eq_nsmul ℚ,
    inv_smul_smul₀ (by positivity), hv]

/-- A chart presentation for conversion, possibly on a neighbourhood, a
fibre or a thickening. In all cases ch takes values at the marked fibre. -/
structure Charts (K H : Type) [CommRing K] [CommRing H] [Algebra ℚ H] (a d : ℕ) where
  R : Type
  [ring : CommRing R]
  V : Type
  [group : AddCommGroup V]
  B : Type
  U : Type
  g : BundleData K R V H B U a d

attribute [instance] Charts.ring Charts.group

variable {K : Type} [CommRing K]

def Pure (D : Charts K H a d) (c : ℕ) (β : H) (k : ℤ) :=
  ∃ P Q, (∀ i < c, D.g.ch i (D.g.cls P - D.g.cls Q) = 0) ∧
    D.g.ch c (D.g.cls P - D.g.cls Q) = (k : ℚ) • β

/-- A fixed denominator gives a specified inverse scalar, before the
choice of the generating sections. -/
theorem convert_pure (D : Charts K H a d) (hc : 0 < c) {β : H} {k : ℤ}
    (hk : k ≠ 0) (h : Pure D c β k) (e₀ : ℕ) :
    ∃ (G : D.B) (M : SquareForms K a d) (e : ℕ), e₀ ≤ e ∧ ImageBundle D.g G e M ∧
      ∃ v : ℚ, β = (k : ℚ)⁻¹ • D.g.ch c (D.g.cls G) + v • D.g.pol^c := by
  obtain ⟨P,Q,below,lead⟩ := h
  obtain ⟨G,M,e,r,b,t,he,im,hch,_⟩ := lemma_conversion D.g hc P Q β k hk e₀ below lead
  refine ⟨G,M,e,he,im,-((k : ℚ)⁻¹ * correction r (b+t) c),?_⟩
  have hn : (k : ℚ) ≠ 0 := by exact_mod_cast hk
  rw [hch, smul_add, inv_smul_smul₀ hn, neg_smul, mul_smul, add_neg_cancel_right]

/-- Global and fibrewise Riemann--Roch, restriction, and the full-system
incidences. Classes are expressed in transported coordinates. The open at
degree e avoids the images of its finitely many nondominating components.
The trace law on that open is for individual images, independently of β. -/
structure CycleGeometry (c : ℕ) (X : Type) [TopologicalSpace X] where
  hc : 0 < c
  alg : X → Submodule ℚ H
  restrict : ∀ x, LinearMap.range F.cl ≤ alg x
  K₀ : Type
  [baseRing : CommRing K₀]
  globalData : Charts K₀ H a d
  globalPol : globalData.g.pol^c = F.pol
  globalRR : ∀ y, ∃ k : ℤ, k ≠ 0 ∧ Pure globalData c (F.cl y) k
  pull : ∀ G e M, e₀ ≤ e → ImageBundle globalData.g G e M →
    ∀ N ≥ 1, ∃ M', (F.jet 1 N).Valid e₀ e M' ∧
      (F.jet 1 N).ch e M' = globalData.g.ch c (globalData.g.cls G)
  fibre : X → Charts ℂ H a d
  fibrePol : ∀ x, (fibre x).g.pol^c = F.pol
  fibreRR : ∀ x β, β ∈ F.flat → β ∈ alg x → ∃ k : ℤ, k ≠ 0 ∧ Pure (fibre x) c β k
  good : ℕ → Set X
  opens : ∀ e, IsOpen (good e)
  dense : ∀ e, Dense (good e)
  trace : ∀ x e, e₀ ≤ e → x ∈ good e → ∀ G M, ImageBundle (fibre x).g G e M →
    (fibre x).g.ch c ((fibre x).g.cls G) ∈ F.flat →
    ∃ (n : ℕ) (_ : 0 < n) (y : Y),
      F.cl y = n • (fibre x).g.ch c ((fibre x).g.cls G)

attribute [instance] CycleGeometry.baseRing

variable {X : Type} [TopologicalSpace X] [BaireSpace X] [Nonempty X]

omit [BaireSpace X] [Nonempty X] in
theorem global_bounded (G : CycleGeometry F c X) {β : H} (h : β ∈ LinearMap.range F.cl) :
    ∃ L : ℝ, ∀ N ≥ 1, F.B β N ≤ ENNReal.ofReal L := by
  obtain ⟨y,rfl⟩ := h
  obtain ⟨k,hk,hp⟩ := G.globalRR y
  obtain ⟨V,M,e,he,im,v,hv⟩ := convert_pure _ G.hc hk hp e₀
  refine ⟨cost e ((2*d)^2 * (e+a).choose a), fun N hN => ?_⟩
  obtain ⟨M',hm,heq⟩ := G.pull V e M he im N hN
  have rep : (F.jet 1 N).Rep e₀ F.pol (F.cl y) (k : ℚ)⁻¹ e M' := by
    refine ⟨hm,inv_ne_zero (by exact_mod_cast hk),v,?_⟩
    rwa [heq, ← G.globalPol]
  exact ((F.jet 1 N).minimum_le rep).trans (ENNReal.ofReal_le_ofReal
    (add_le_add_left (Nat.cast_le.mpr (width_bound (K := ℂ) M' e)) _))

theorem total_of_fibres (G : CycleGeometry F c X) {β : H} (hβ : β ∈ F.flat) (h : ∀ x, β ∈ G.alg x) :
    β ∈ LinearMap.range F.cl := by
  obtain ⟨x,hx⟩ := (dense_iInter_of_isOpen G.opens G.dense).nonempty
  obtain ⟨k,hk,hp⟩ := G.fibreRR x β hβ (h x)
  obtain ⟨V,M,e,he,im,v,hv⟩ := convert_pure _ G.hc hk hp e₀
  obtain ⟨n,hn,y,hy⟩ := G.trace x e he (Set.mem_iInter.mp hx e) V M im
    (flat_character hβ (by rw [G.fibrePol]; exact F.clFlat F.polarization)
      (inv_ne_zero (by exact_mod_cast hk)) hv)
  obtain ⟨z,hz⟩ := F.polarization
  refine ⟨(k : ℚ)⁻¹ • ((n : ℚ)⁻¹ • y) + v • z, ?_⟩
  rw [map_add, map_smul, map_smul, map_smul, hy, hz, ← Nat.cast_smul_eq_nsmul ℚ,
    inv_smul_smul₀ (by positivity), ← G.fibrePol x, hv]

def Obstruction (C : ℕ) (β : H) : Prop :=
  β ∉ LinearMap.range F.cl → ∀ h N : ℕ, 0 < h → 0 < N →
    ∀ u e (M : SquareForms (F.jet h N).T a d), (F.jet h N).Rep e₀ F.pol β u e M →
      N ≤ h * (C * (e+2)^C * C^(width ℂ M e))

theorem total_of_sublog {C : ℕ} (hC : 1 < C) {β : H} (bound : Obstruction F C β)
    (hs : Sublog (F.B β)) : β ∈ LinearMap.range F.cl := by
  by_contra hn
  have hp : 0 < (C : ℝ) := by exact_mod_cast (show 0 < C by omega)
  have hz : 0 < (3 * C : ℝ)⁻¹ := by positivity
  have hl : ENNReal.ofReal ((3 * C : ℝ)⁻¹) ≤
      liminf (fun N : ℕ => F.B β N / ENNReal.ofReal (Real.log N)) atTop := by
    rw [liminf_eq_iSup_iInf_of_nat]
    refine le_iSup_of_le 2 (le_iInf fun N => le_iInf fun hN => ?_)
    have hlog : 0 < Real.log N := Real.log_pos (by exact_mod_cast (show 1 < N by omega))
    rw [ENNReal.le_div_iff_mul_le (.inl (ENNReal.ofReal_pos.mpr hlog).ne')
      (.inl ENNReal.ofReal_ne_top), ← ENNReal.ofReal_mul hz.le]
    refine le_iInf fun u => le_iInf fun e => le_iInf fun M => le_iInf fun hM =>
      ENNReal.ofReal_le_ofReal ?_
    have hh := bound hn 1 N one_pos (by omega) u e M hM
    rw [one_mul] at hh
    exact (inv_mul_le_iff₀ (by positivity : 0 < (3 * C : ℝ))).mpr
      (log_bound hC (by omega : 1 < N) hh)
  unfold Sublog at hs
  exact (ENNReal.ofReal_pos.mpr hz).not_ge (hl.trans_eq hs)

/-- §1. One constant before the choice of class, order, ramification,
degree, matrix, or its coefficient space. Take h = 1 for the original arc. -/
theorem theorem_main (G : CycleGeometry F c X) :
    ∃ C : ℕ, 1 < C ∧ ∀ β ∈ F.flat,
      (β ∈ LinearMap.range F.cl ↔ ∀ x, β ∈ G.alg x) ∧
      (β ∈ LinearMap.range F.cl ↔ ∃ L : ℝ, ∀ N ≥ 1, F.B β N ≤ ENNReal.ofReal L) ∧
      (β ∈ LinearMap.range F.cl ↔ Sublog (F.B β)) ∧ Obstruction F C β := by
  obtain ⟨C,hC,cap⟩ := threshold_bound m b a d A
  refine ⟨C,hC,fun β hβ => ?_⟩
  have hb : Obstruction F C β := by
    intro hn h N hh hN u e M rep
    exact (le_of_not_gt fun hlt => hn (one_step F hβ hh hN rep hlt)).trans
      (Nat.mul_le_mul_left _ (cap e _))
  have back := total_of_sublog F hC hb
  exact ⟨⟨fun hy x => G.restrict x hy, total_of_fibres F G hβ⟩,
    ⟨global_bounded F G, fun h => back (bounded_sublog h)⟩,
    ⟨fun h => bounded_sublog (global_bounded F G h), back⟩,hb⟩

/-- Equal section maps have the same minors and central image character.
The section module in entry degree need not be the large-minor module. -/
structure EntrySections (e : ℕ) (coeff : Fin (d+1) → ℚ) where
  W : Type
  [add : AddCommGroup W]
  [modW : Module J.T W]
  [fin : Module.Finite J.T W]
  res : MvPolynomial (Fin (a+1)) J.T →ₗ[J.T] W
  hilb : (Module.finrank (IsLocalRing.ResidueField J.T) (Fibre J.T W) : ℚ) =
    ∑ i, coeff i * (e : ℚ)^i.val
  gen : Submodule.span (IsLocalRing.ResidueField J.T)
    (Set.range fun t : Sym (Fin (a+1)) e =>
      (1 : IsLocalRing.ResidueField J.T) ⊗ₜ[J.T] res (monomial (Sym.equivNatSum _ e t).val 1)) = ⊤
  ext : ∀ M M' : SquareForms J.T a d,
    (∀ i j, (M i j).IsHomogeneous e) → (∀ i j, (M' i j).IsHomogeneous e) →
    (∀ i j, res (M' i j) = res (M i j)) →
    (LargeOnJet M e (J.res e) ↔ LargeOnJet M' e (J.res e)) ∧
    (SmallOnCentre M J.points ↔ SmallOnCentre M' J.points) ∧ J.ch e M' = J.ch e M

attribute [instance] EntrySections.add EntrySections.modW EntrySections.fin

theorem rewrite_rep {pol β : H} {u : ℚ} {M : SquareForms J.T a d}
    (hM : J.Rep e₀ pol β u e M) (he : 1 ≤ e) {coeff : Fin (d+1) → ℚ}
    (S : EntrySections J e coeff) :
    ∃ M', J.Rep e₀ pol β u e M' ∧ width ℂ M' e ≤ ((2*d)^2 * hilbertConstant coeff) * e^d := by
  obtain ⟨M',hom,eq,hw⟩ := cor_twist he M S.res coeff S.hilb S.gen
  obtain ⟨⟨hc,h,hl,hs⟩,hu,v,hv⟩ := hM
  obtain ⟨large,small,hch⟩ := S.ext M M' h hom eq
  exact ⟨M',⟨⟨hc,hom,large.mp hl,small.mp hs⟩,hu,v,by rwa [hch]⟩,hw⟩

theorem twist_test (β : H) (hβ : β ∈ F.flat) (N e : ℕ → ℕ) (hN : Tendsto N atTop atTop)
    (ho : (fun i => (e i : ℝ)) =o[atTop] (fun i => Real.log (N i) ^ (d : ℝ)⁻¹))
    (coeff : Fin (d+1) → ℚ)
    (data : ∀ i, Nonempty (EntrySections (F.jet 1 (N i)) (e i) coeff) ∧
      ∃ u M, (F.jet 1 (N i)).Rep e₀ F.pol β u (e i) M) : β ∈ LinearMap.range F.cl := by
  choose u M hm using fun i => (data i).2
  have he (i) := F.cutoff.trans (hm i).1.1
  choose M' rep small using fun i => rewrite_rep _ (hm i) (he i) (Classical.choice (data i).1)
  have large := twist_eventually m b a d A _ F.hd e (fun i => width ℂ (M' i) (e i)) N hN
    (Eventually.of_forall he) (Eventually.of_forall small) ho
  obtain ⟨i,hi,hpos⟩ := (large.and (hN.eventually (eventually_gt_atTop 0))).exists
  exact one_step F hβ one_pos hpos (rep i) (by rwa [one_mul])

/-! ## §5. The denominator is cleared once in the inverse limit. -/

/-- BEK and comparison supply the virtual differences on the thickenings.
Only the central characters, and no prescribed lifts of central bundles,
occur in this condition. -/
def VirtualLifts (D : ∀ N, Charts (F.jet 1 N).T H a d) (c : ℕ) (β : H) :=
  ∃ k : ℤ, 0 < k ∧ ∀ N ≥ 1, Pure (D N) c β k

structure AbelianGeometry (G : CycleGeometry F c X) (x : X) where
  data : ∀ N, Charts (F.jet 1 N).T H a d
  pol : ∀ N ≥ 1, (data N).g.pol^c = F.pol
  image : ∀ N ≥ 1, ∀ V e M, e₀ ≤ e → ImageBundle (data N).g V e M →
    (F.jet 1 N).Valid e₀ e M ∧ (F.jet 1 N).ch e M = (data N).g.ch c ((data N).g.cls V)
  bek : ∀ β ∈ F.flat, β ∈ G.alg x → VirtualLifts F data c β

def UniformScalar (β : H) := ∃ u : ℚ, u ≠ 0 ∧ ∀ N ≥ 1,
  ∃ e M, (F.jet 1 N).Rep e₀ F.pol β u e M

omit [BaireSpace X] [Nonempty X] in
/-- §5. The CM case, the version quantified over families and the
eightfold application are finite_cm, finite_criterion and prym_all_orders. -/
theorem theorem_finite (G : CycleGeometry F c X) (x : X) (D : AbelianGeometry F G x)
    {β : H} (hβ : β ∈ F.flat) (hx : β ∈ G.alg x) :
    UniformScalar F β ∧ ∀ N ≥ 1, F.B β N < ⊤ := by
  obtain ⟨k,hk,h⟩ := D.bek β hβ hx
  have hu : (k : ℚ)⁻¹ ≠ 0 := inv_ne_zero (by exact_mod_cast hk.ne')
  have jets : ∀ N ≥ 1, ∃ e M, (F.jet 1 N).Rep e₀ F.pol β (k : ℚ)⁻¹ e M := by
    intro N hN
    obtain ⟨V,M,e,he,im,v,hv⟩ := convert_pure _ G.hc hk.ne' (h N hN) e₀
    obtain ⟨valid,eq⟩ := D.image N hN V e M he im
    exact ⟨e,M,valid,hu,v,by rwa [eq, ← D.pol N hN]⟩
  refine ⟨⟨_,hu,jets⟩,fun N hN => ?_⟩
  obtain ⟨e,M,hM⟩ := jets N hN
  exact ((F.jet 1 N).minimum_le hM).trans_lt ENNReal.ofReal_lt_top

theorem prym_all_orders (F : Family H Y m b a 8 A e₀)
    (D : ∀ N, Charts (F.jet 1 N).T H a 8) (read : H →ₗ[ℚ] PrymSpace)
    (β : H) (hβ : read β = betaP) (ht : ∀ N ≥ 1, ∃ t : ℚ, read ((D N).g.pol^4) = t • thetaFour)
    (lifts : VirtualLifts F D 4 β) :
    ∃ k : ℤ, 0 < k ∧ ∀ N ≥ 1, ∃ (V : (D N).B)
      (M : Matrix (Fin 16) (Fin 16) (MvPolynomial (Fin (a+1)) (F.jet 1 N).T)) (e : ℕ),
      e₀ ≤ e ∧ ImageBundle (D N).g V e M ∧ (D N).g.rank V = 8 ∧
      prymPair betaP (read ((D N).g.ch 4 ((D N).g.cls V))) = 18*k ∧
      primitiveSquare (read ((D N).g.ch 4 ((D N).g.cls V))) = 18*(k : ℚ)^2 := by
  obtain ⟨k,hk,h⟩ := lifts
  refine ⟨k,hk,fun N hN => ?_⟩
  obtain ⟨t,ht⟩ := ht N hN
  obtain ⟨P,Q,hp,hq⟩ := h N hN
  exact prym_matrix (D N).g read β hβ t ht P Q k hk e₀ hp hq

end Jets

/-- A CM-centred test in a collection of families of possibly different
dimensions. The CM theorem is used only at the distinguished point. -/
structure CMTest (Class : Type) (alg : Class → Prop) where
  m : ℕ
  b : ℕ
  a : ℕ
  d : ℕ
  A : ℕ
  e₀ : ℕ
  c : ℕ
  H : Type
  [ring : CommRing H]
  [algebra : Algebra ℚ H]
  Y : Type
  [group : AddCommGroup Y]
  [modY : Module ℚ Y]
  X : Type
  [topology : TopologicalSpace X]
  [baire : BaireSpace X]
  x : X
  F : Family H Y m b a d A e₀
  G : CycleGeometry F c X
  abelian : AbelianGeometry F G x
  β : H
  flat : β ∈ F.flat
  value : X → Class
  compare : ∀ y, alg (value y) ↔ β ∈ G.alg y
  cm : alg (value x)

attribute [instance] CMTest.ring CMTest.algebra CMTest.group CMTest.modY
  CMTest.topology CMTest.baire

theorem finite_cm {Class : Type} {alg : Class → Prop} (T : CMTest Class alg) :
    UniformScalar T.F T.β ∧ ∀ N ≥ 1, T.F.B T.β N < ⊤ :=
  theorem_finite _ T.G T.x T.abelian T.flat ((T.compare _).mp T.cm)

/-- Deligne's family construction is the coverage hypothesis. Class
indexes the positive-codimension rational Hodge classes under consideration. -/
theorem finite_criterion {Class I : Type} {alg : Class → Prop} (T : I → CMTest Class alg)
    (cover : ∀ z : Class, ∃ i y, (T i).value y = z) :
    (∀ z, alg z) ↔ ∀ i, Sublog ((T i).F.B (T i).β) := by
  have bridge (i : I) : (∀ y, alg ((T i).value y)) ↔ Sublog ((T i).F.B (T i).β) := by
    let : Nonempty (T i).X := ⟨(T i).x⟩
    obtain ⟨_,_,h⟩ := theorem_main _ (T i).G
    exact (forall_congr' (T i).compare).trans
      ((h (T i).β (T i).flat).1.symm.trans (h (T i).β (T i).flat).2.2.1)
  refine ⟨fun h i => (bridge i).mp fun _ => h _, fun h z => ?_⟩
  obtain ⟨i,y,rfl⟩ := cover z
  exact (bridge i).mpr (h i) y

/-! ## §6. Cutting from a horizontal cone of small intrinsic dimension -/

open Proofs.Shared.SH_G3 AS_A2 AS_G1

/-- This potential pays for one vertical cut and for the height of any
one horizontal child. Only a polynomial in the ambient dimension occurs. -/
def overhead (q : ℕ) (H : ℝ) := H + ((q : ℝ)+1)^2 + 1

def energy {q : ℕ} (H : ℝ) (v : Node q) :=
  height v.chow + v.δ * overhead q H

theorem energy_step {q : ℕ} {H : ℝ} (hH : 0 ≤ H) (v : Node q) (hd : 1 ≤ d) (ha : a ≤ d) :
    cutBound q a v.δ H (height v.chow) ≤ (d : ℝ) * energy H v := by
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have ha' : (a : ℝ) ≤ d := by exact_mod_cast ha
  have hh := height_nonneg v.chow
  have hlog : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
  calc
    _ ≤ v.δ * H * (d : ℝ) + d * height v.chow +
        ((q : ℝ)+1)^2 * d * v.δ * 1 := by
      unfold cutBound
      exact add_le_add (add_le_add (le_mul_of_one_le_right (by positivity) hd')
        (mul_le_mul_of_nonneg_right ha' hh)) (by gcongr)
    _ ≤ _ := by
      unfold energy overhead
      nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) d) (Nat.cast_nonneg (α := ℝ) v.δ)]

theorem degree_union {α ι : Type} {q : ℕ} (N : α → Node q)
    (u : Finset ι) (V : ι → Finset α) :
    degreeCost N (u.biUnion V) ≤ ∑ i ∈ u, degreeCost N (V i) := by
  unfold degreeCost
  simp only [← Nat.cast_sum]
  exact Nat.cast_le.mpr (AS_G2.union_degree u V _)

/-- A depth bound valid for an arbitrary starting node. In particular,
there is no factor exponential in q. -/
theorem cone_cutting {α : Type} {q k : ℕ} {H : ℝ} {N : α → Node q}
    {v : α} {V : Finset α} {E : Finset ℕ} (tree : Cutting N d H v V E)
    (hd : 1 ≤ d) (hH : 0 ≤ H) (hk : (N v).b < k) :
    degreeCost N V + primeCost E ≤
      (N v).δ * energy H (N v) * (3 * (d : ℝ)^2)^k := by
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hbase : 1 ≤ 3 * (d : ℝ)^2 := by nlinarith
  have ov : 1 ≤ overhead q H := by unfold overhead; nlinarith [sq_nonneg ((q : ℝ)+1)]
  have en (x : α) : 1 ≤ energy H (N x) :=
    (one_le_mul_of_one_le_of_one_le (by exact_mod_cast (N x).pos) ov).trans
      (le_add_of_nonneg_left (height_nonneg _))
  induction tree generalizing k with
  | stop v =>
    simp only [degreeCost, Finset.sum_singleton, primeCost, Finset.sum_empty, add_zero]
    rw [mul_assoc]
    exact le_mul_of_one_le_right (by positivity)
      (one_le_mul_of_one_le_of_one_le (en _) (one_le_pow₀ hbase))
  | @step v r w S cut link L P sub ih =>
    cases k with
    | zero => omega
    | succ k =>
      obtain ⟨sum,vert,hg,child⟩ := arithmetic_bezout_bound cut
      have deg : (∑ i, (N (w i)).δ) ≤ (N v).δ * d :=
        sum.trans ((Nat.mul_le_mul_right _ cut.deg).trans_eq (Nat.mul_comm ..))
      have degR : ∑ i, ((N (w i)).δ : ℝ) ≤ (N v).δ * (d : ℝ) := by exact_mod_cast deg
      have cutH := energy_step hH (N v) hd cut.deg
      have hdv : (N v).δ * overhead q H ≤ energy H (N v) :=
        le_add_of_nonneg_left (height_nonneg _)
      have bound (i) : energy H (N (w i)) ≤ 2 * d * energy H (N v) := by
        have hdi := (Finset.single_le_sum (f := fun j => (N (w j)).δ)
          (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)).trans deg
        have di : ((N (w i)).δ : ℝ) ≤ (N v).δ * (d : ℝ) := by exact_mod_cast hdi
        have hi : (N (w i)).δ * overhead q H ≤ (d : ℝ) * energy H (N v) :=
          (mul_le_mul_of_nonneg_right di (zero_le_one.trans ov)).trans
            (by rw [mul_right_comm, mul_comm]; exact mul_le_mul_of_nonneg_left hdv (by positivity))
        have hc := (link i).height_eq.trans_le ((child i).trans cutH)
        unfold energy at *
        linarith
      let D := (3 * (d : ℝ)^2)^k
      have hD : 1 ≤ D := one_le_pow₀ hbase
      have hv : 0 ≤ energy H (N v) := zero_le_one.trans (en v)
      have tail : degreeCost N (Finset.univ.biUnion L) + primeCost (Finset.univ.biUnion P) ≤
          ((N v).δ * (d : ℝ)) * (2 * d * energy H (N v)) * D := by
        refine (add_le_add (degree_union N _ L) (AS_G2.union_primes _ P)).trans ?_
        rw [← Finset.sum_add_distrib]
        refine le_trans (b := ∑ i, (N (w i)).δ * (2 * d * energy H (N v)) * D) ?_ ?_
        · refine Finset.sum_le_sum fun i _ =>
            (ih i (k := k) (by have := (link i).1; omega)).trans ?_
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (bound i)
            (Nat.cast_nonneg _)) (zero_le_one.trans hD)
        · rw [← Finset.sum_mul, ← Finset.sum_mul]
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right degR (by positivity))
            (zero_le_one.trans hD)
      have hs : primeCost (S ∪ Finset.univ.biUnion P) ≤
          (d : ℝ) * energy H (N v) + primeCost (Finset.univ.biUnion P) := by
        refine le_trans ?_ (add_le_add (vert.trans (hg.trans cutH)) le_rfl)
        unfold primeCost
        rw [← Finset.sum_union_inter]
        exact le_add_of_nonneg_right (Finset.sum_nonneg fun i _ => Real.log_natCast_nonneg i)
      refine (add_le_add le_rfl hs).trans ?_
      rw [add_left_comm, pow_succ]
      refine (add_le_add le_rfl tail).trans ?_
      have haux : 1 ≤ (N v).δ * (d : ℝ) * D :=
        one_le_mul_of_one_le_of_one_le
          (one_le_mul_of_one_le_of_one_le (by exact_mod_cast (N v).pos) hd') hD
      have hmul := le_mul_of_one_le_right (mul_nonneg (Nat.cast_nonneg (α := ℝ) d) hv) haux
      change _ ≤ (N v).δ * energy H (N v) * (D * _)
      linarith only [hmul]

/-- Logarithmic height of an integral determinant with bounded entries.
The coarse quadratic term also handles the empty determinant. -/
theorem det_height {n : ℕ} {σ : Type} (M : Matrix (Fin n) (Fin n) (MvPolynomial σ ℤ))
    {H : ℝ} (hH : 0 ≤ H) (h : ∀ i j, height (M i j) ≤ H) :
    height M.det ≤ (n : ℝ)^2 + n * H := by
  have prod (π : Equiv.Perm (Fin n)) (u : Finset (Fin n)) :
      (l1Norm (∏ i ∈ u, M (π i) i) : ℝ) ≤ Real.exp H ^ u.card := by
    induction u using Finset.induction_on with
    | empty =>
      rw [Finset.prod_empty, Finset.card_empty, pow_zero, ← C_1, C_apply, l1Norm_monomial]
      norm_num
    | insert i u hi ih =>
      rw [Finset.prod_insert hi, Finset.card_insert_of_notMem hi, pow_succ']
      refine (Nat.cast_le.mpr (l1Norm_mul _ _)).trans ?_
      rw [Nat.cast_mul]
      exact mul_le_mul ((l1_le_exp_height _).trans (Real.exp_le_exp.mpr (h _ _)))
        ih (by positivity) (by positivity)
  have hp : (l1Norm M.det : ℝ) ≤ (n.factorial : ℝ) * (Real.exp H)^n := by
    rw [Matrix.det_apply']
    refine (Nat.cast_le.mpr (l1_sum _ _)).trans ?_
    rw [Nat.cast_sum]
    refine le_trans (b := ∑ _ : Equiv.Perm (Fin n), (Real.exp H)^n) ?_
      (by simp [Fintype.card_perm])
    refine Finset.sum_le_sum fun π _ => (Nat.cast_le.mpr (l1Norm_mul _ _)).trans ?_
    have h1 : l1Norm (((π.sign : ℤ) : MvPolynomial σ ℤ)) = 1 := by
      rw [← map_intCast (C : ℤ →+* MvPolynomial σ ℤ), C_apply, l1Norm_monomial]
      rcases Int.units_eq_one_or π.sign with h | h <;> simp [h]
    rw [h1, one_mul]
    simpa using prod π Finset.univ
  by_cases hz : l1Norm M.det = 0
  · rw [height, hz, Nat.cast_zero, Real.log_zero]; positivity
  apply (Real.log_le_iff_le_exp (by exact_mod_cast Nat.pos_of_ne_zero hz :
    0 < (l1Norm M.det : ℝ))).mpr
  rw [Real.exp_add, Real.exp_nat_mul, sq, Real.exp_nat_mul]
  refine hp.trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
  refine (Nat.cast_le.mpr (Nat.factorial_le_pow _)).trans ?_
  rw [Nat.cast_pow]
  exact pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp (n : ℝ)]) _

/-- A list has a single budget and is chosen before the characteristic.
The convention height(0) = 0 agrees with log max(1, ‖·‖₁) over ℤ. -/
structure IntegralSystem (a d e₀ : ℕ) (B : ℝ) where
  s : ℕ
  e : ℕ
  slots : (s : ℝ) ≤ B
  stable : e₀ ≤ e
  degree : (e : ℝ) ≤ Real.exp B
  basis : Fin s → SquareForms ℤ a d
  homogeneous : ∀ i j k, (basis i j k).IsHomogeneous e
  size : ∀ i j k, height (basis i j k) ≤ Real.exp B

structure Catalogue (a d e₀ : ℕ) (B : ℝ) where
  n : ℕ
  count : (n : ℝ) ≤ Real.exp B
  sys : Fin n → IntegralSystem a d e₀ B

variable {B : ℝ}

def member (S : IntegralSystem a d e₀ B) {K : Type} [CommRing K] (y : Fin S.s → K) :
    SquareForms K a d :=
  Matrix.of fun i j => ∑ k, C (y k) * map (Int.castRingHom K) (S.basis k i j)

theorem member_homogeneous (S : IntegralSystem a d e₀ B) {K : Type} [CommRing K]
    (y : Fin S.s → K) (i j : Fin (2*d)) : (member S y i j).IsHomogeneous S.e := by
  simp only [member,Matrix.of_apply]
  exact IsHomogeneous.sum _ _ _ fun k _ =>
    ((S.homogeneous k i j).map (Int.castRingHom K)).C_mul _

/-- All estimates below use the sum of the parameter counts, but only
the maximum of the degrees. -/
structure Budget (t : ℕ) where
  B : ℝ
  hB : 2 ≤ B
  s : ℕ
  e : ℕ
  slots : (s : ℝ) ≤ t * B
  degree : (e : ℝ) ≤ Real.exp B
  input : ℝ → Prop
  small : ∀ h, input h → h ≤ Real.exp B

def tupleBudget (L : Catalogue a d e₀ B) (hB : 2 ≤ B) (j : Fin t → Fin L.n) :
    Budget t where
  B := B
  hB := hB
  s := ∑ i, (L.sys (j i)).s
  e := Finset.univ.sup fun i => (L.sys (j i)).e
  slots := by
    rw [Nat.cast_sum]
    simpa using (Finset.sum_le_sum (s := Finset.univ) fun i _ => (L.sys (j i)).slots)
  degree := by
    rw [← Nat.le_floor_iff (Real.exp_pos _).le]
    exact Finset.sup_le fun i _ => Nat.le_floor (L.sys (j i)).degree
  input h := h = 0 ∨ ∃ i k u v, h ≤ height ((L.sys (j i)).basis k u v)
  small h hh := by
    rcases hh with rfl|⟨i,k,u,v,hv⟩
    · exact (Real.exp_pos _).le
    exact hv.trans ((L.sys (j i)).size k u v)

namespace Budget
variable (w : Budget t)

def D (A a d : ℕ) := D_e A a d w.e
def ambient (m A a d : ℕ) := q m w.s (w.D A a d)
def mac (m A a d : ℕ) := (m + ((m+1)*(w.D A a d - 1)+1)).choose m
def rows (a d : ℕ) := 1 + SM_A1.L a d w.e

/-- Entry bound for a bordered determinant, allowing either fixed
generators or a coefficient of a large minor of a pencil. -/
def entry (A d : ℕ) : ℝ :=
  A + ((d : ℝ)+1)^2 + ((d : ℝ)+1) * (w.s + Real.exp w.B)

def cutHeight (A a d : ℕ) : ℝ :=
  (w.rows a d : ℝ)^2 + w.rows a d * w.entry A d

def initial (m A a d : ℕ) : ℝ :=
  let n : ℝ := w.mac m A a d
  let u : ℝ := w.s + 1
  n^2 + n * u^2 + ((w.ambient m A a d : ℝ)+1)^2 * n * u

def allowance (m A a d : ℕ) : ℝ :=
  let δ := (w.D A a d : ℝ)^m
  δ * (w.initial m A a d + δ * overhead (w.ambient m A a d) (w.cutHeight A a d)) *
    (3 * (l d : ℝ)^2)^(m+w.s+1)

/-- Exponential bounds indexed by all budgets at once. -/
def ExpBound (f : Budget t → ℝ) :=
  (∀ w, 0 ≤ f w) ∧ ∃ C : ℝ, 0 ≤ C ∧ ∀ w, f w ≤ Real.exp (C*w.B)

namespace ExpBound
variable {f g : Budget t → ℝ}

theorem const (n : ℝ) (hn : 0 ≤ n) : ExpBound (t := t) (fun _ => n) := by
  refine ⟨fun _ => hn,n,hn,fun w => ?_⟩
  nlinarith [w.hB, Real.add_one_le_exp (n*w.B)]

theorem one : ExpBound (t := t) (fun _ => 1) := const _ zero_le_one

theorem mono (hf : ExpBound f) (hn : ∀ w, 0 ≤ g w) (h : ∀ w, g w ≤ f w) : ExpBound g := by
  obtain ⟨C,hC,hc⟩ := hf.2
  exact ⟨hn,C,hC,fun w => (h w).trans (hc w)⟩

theorem mul (hf : ExpBound f) (hg : ExpBound g) : ExpBound (fun w => f w * g w) := by
  obtain ⟨C,hC,hc⟩ := hf.2
  obtain ⟨D,hD,hd⟩ := hg.2
  refine ⟨fun w => mul_nonneg (hf.1 w) (hg.1 w),C+D,by positivity,fun w => ?_⟩
  rw [add_mul,Real.exp_add]
  exact mul_le_mul (hc w) (hd w) (hg.1 w) (Real.exp_pos _).le

theorem add (hf : ExpBound f) (hg : ExpBound g) : ExpBound (fun w => f w + g w) := by
  obtain ⟨C,hC,hc⟩ := hf.2
  obtain ⟨D,hD,hd⟩ := hg.2
  refine ⟨fun w => add_nonneg (hf.1 w) (hg.1 w),C+D+1,by positivity,fun w => ?_⟩
  have hw : 0 ≤ w.B := by linarith [w.hB]
  have hh : f w + g w ≤ Real.exp ((C+D)*w.B) + Real.exp ((C+D)*w.B) :=
    add_le_add ((hc w).trans (Real.exp_le_exp.mpr (by gcongr; linarith)))
      ((hd w).trans (Real.exp_le_exp.mpr (by gcongr; linarith)))
  rw [add_mul _ 1,one_mul,Real.exp_add]
  refine hh.trans ?_
  rw [← mul_two]
  exact mul_le_mul_of_nonneg_left (by linarith [w.hB,Real.add_one_le_exp w.B]) (Real.exp_pos _).le

theorem pow (hf : ExpBound f) (n : ℕ) : ExpBound (fun w => f w ^ n) := by
  induction n with
  | zero => simpa using (one (t := t))
  | succ n ih => simp only [pow_succ]; exact ih.mul hf

theorem choose {v : Budget t → ℕ} (hv : ExpBound fun w => (v w : ℝ)) (n : ℕ) :
    ExpBound fun w => ((v w).choose n : ℝ) :=
  (hv.pow n).mono (fun w => by positivity) (fun w => by exact_mod_cast Nat.choose_le_pow (v w) n)

end ExpBound

/-- Only the power at the end of allowance has a varying exponent. -/
theorem allowance_bound (m A a d t : ℕ) :
    ExpBound (t := t) (fun w => w.allowance m A a d) := by
  have cn (n : ℕ) := ExpBound.const (t := t) (n : ℝ) (by positivity)
  have one := ExpBound.one (t := t)
  have ex : ExpBound (t := t) (fun w => Real.exp w.B) :=
    ⟨fun _ => (Real.exp_pos _).le,1,zero_le_one,fun _ => by simp⟩
  have he : ExpBound (t := t) (fun w => (w.e : ℝ)) :=
    ex.mono (fun _ => by positivity) Budget.degree
  have hs : ExpBound (t := t) (fun w => (w.s : ℝ)) :=
    ((cn t).mul ex).mono (fun _ => by positivity) fun w =>
      w.slots.trans (mul_le_mul_of_nonneg_left (by linarith [Real.add_one_le_exp w.B])
        (Nat.cast_nonneg _))
  have rows : ExpBound (t := t) fun w => (w.rows a d : ℝ) := by
    unfold rows SM_A1.L
    simp only [Nat.cast_add,Nat.cast_one]
    apply one.add
    apply ExpBound.choose
    simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_one]
    exact (((cn d).add one).mul he).add (cn a)
  have hD : ExpBound (t := t) fun w => (w.D A a d : ℝ) := by
    simp only [D, D_e, Nat.cast_mul]
    exact (cn (max 1 A)).mul rows
  have hq : ExpBound (t := t) fun w => (w.ambient m A a d : ℝ) := by
    have base : ExpBound (t := t) fun w => ((m+w.D A a d : ℕ) : ℝ) := by
      simp only [Nat.cast_add]; exact (cn m).add hD
    refine (((base.choose m).add hs)).mono (fun _ => by positivity) fun w => ?_
    unfold ambient q
    rw [Nat.cast_add]
    exact add_le_add (Nat.cast_le.mpr (Nat.sub_le ..)) le_rfl
  have mac : ExpBound (t := t) fun w => (w.mac m A a d : ℝ) := by
    unfold mac
    apply ExpBound.choose
    simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_one]
    exact (cn m).add ((((cn m).add one).mul
      (hD.mono (fun _ => by positivity) fun _ => Nat.cast_le.mpr (Nat.sub_le ..))).add one)
  have height : ExpBound (t := t) fun w => w.cutHeight A a d :=
    (rows.pow 2).add (rows.mul (((cn A).add (((cn d).add one).pow 2)).add
      (((cn d).add one).mul (hs.add ex))))
  have init : ExpBound (t := t) fun w => w.initial m A a d :=
    ((mac.pow 2).add (mac.mul ((hs.add one).pow 2))).add
      ((((hq.add one).pow 2).mul mac).mul (hs.add one))
  have dim : ExpBound (t := t) fun w => (3 * (l d : ℝ)^2)^(m+w.s+1) := by
    let z := 3 * (l d : ℝ)^2
    have hz : 0 < z := by unfold z l; positivity
    refine ⟨fun w => (pow_pos hz _).le, ((m:ℝ)+t+1)*z, by positivity, fun w => ?_⟩
    change z ^ _ ≤ _
    rw [← Real.log_le_iff_le_exp (pow_pos hz _),Real.log_pow]
    have h : ((m+w.s+1 : ℕ) : ℝ) ≤ ((m:ℝ)+t+1)*w.B := by
      push_cast
      nlinarith [w.slots,w.hB,Nat.cast_nonneg (α := ℝ) m]
    rw [mul_right_comm _ z]
    exact (mul_le_mul_of_nonneg_left (Real.log_le_self hz.le)
      (Nat.cast_nonneg _)).trans (mul_le_mul_of_nonneg_right h hz.le)
  exact ((hD.pow m).mul (init.add ((hD.pow m).mul
    ((height.add ((hq.add one).pow 2)).add one)))).mul dim

end Budget

def intRules (n : ℕ) : DegreeRules (Forms n) where
  ok p b _ := p.totalDegree ≤ b
  const z := by rw [← map_intCast (C : ℤ →+* Forms n),totalDegree_C]
  add h k := (totalDegree_add ..).trans (max_le h k)
  mul h k := (totalDegree_mul ..).trans (Nat.add_le_add h k)
  zero _ _ := by simp

theorem det_degree {n k u : ℕ} (M : Matrix (Fin k) (Fin k) (Forms n))
    (h : ∀ i j, (M i j).totalDegree ≤ u) : M.det.totalDegree ≤ k*u := by
  have hh : M.det.totalDegree ≤ ∑ _ : Fin k, u :=
    (intRules n).det M (fun _ => u) (fun _ => 0) h
  simpa using hh

/-- Elimination data for the Macaulay minor. The inputs are the zero
pattern and hyperplane minors, a pure-power specialization and divisibility
from incidence on the irreducible Chow hypersurface. -/
structure Macaulay {q : ℕ} (v : Node q) (s k : ℕ) where
  M : Matrix (Fin k) (Fin k) (Forms ((v.b+1)*(q+1)))
  entries : ∀ i j, M i j = 0 ∨
    ∃ x : Fin (s+1) → Fin (s+1) → Fin ((v.b+1)*(q+1)),
      M i j = (Matrix.of fun u w => X (x u w)).det
  purePowers : ∃ x : Fin ((v.b+1)*(q+1)) → ℤ, M.map (eval x) = 1
  divides : childForm v rfl ∣ M.det

theorem initial_height {q k : ℕ} {v : Node q} (T : Macaulay v s k) (hv : v.b ≤ q) :
    height v.chow ≤ (k : ℝ)^2 + k * ((s : ℝ)+1)^2 + ((q : ℝ)+1)^2 * k * ((s : ℝ)+1) := by
  have h (i j) : height (T.M i j) ≤ ((s : ℝ)+1)^2 ∧
      (T.M i j).totalDegree ≤ s+1 := by
    rcases T.entries i j with he|⟨x,he⟩
    · rw [he]; simp [height]; positivity
    rw [he]
    constructor
    · refine (det_height _ (le_refl 0) ?_).trans (by push_cast; simp)
      intro u w
      rw [Matrix.of_apply, height, X, l1Norm_monomial]
      norm_num
    · simpa using det_degree (Matrix.of fun u w => (X (x u w) : Forms _))
        (u := 1) (by simp)
  have hh := det_height T.M (sq_nonneg ((s : ℝ)+1)) fun i j => (h i j).1
  have hd := det_degree T.M fun i j => (h i j).2
  have hn : T.M.det ≠ 0 := by
    obtain ⟨x,hx⟩ := T.purePowers
    intro hz
    change (eval x).mapMatrix T.M = 1 at hx
    have hdet := RingHom.map_det (eval x) T.M
    rw [hz,map_zero,hx,Matrix.det_one] at hdet
    exact zero_ne_one hdet
  have hf := factor_height_uniform hn T.divides
    (show (v.b+1)*(q+1) ≤ (q+1)^2 by rw [sq]; gcongr)
    (fun i => (degreeOf_le_totalDegree _ i).trans hd)
    (fun u hu => (torus_eval_le _ hu).trans (l1_le_exp_height _))
  rw [childForm, height, l1_rename _ (pack _).injective] at hf
  refine hf.trans (add_le_add hh ?_)
  push_cast
  exact mul_le_of_le_one_right (by positivity) (by linarith [Real.log_two_lt_d9])

theorem pencil_height {n : ℕ} (P : Fin s → Forms n) (h : ∀ i, height (P i) ≤ Real.exp B) :
    height (∑ i, P i) ≤ (s : ℝ) + Real.exp B := by
  by_cases hz : l1Norm (∑ i, P i) = 0
  · rw [height,hz,Nat.cast_zero,Real.log_zero]; positivity
  apply (Real.log_le_iff_le_exp (by exact_mod_cast Nat.pos_of_ne_zero hz :
    0 < (l1Norm (∑ i, P i) : ℝ))).mpr
  refine (Nat.cast_le.mpr (l1_sum _ _)).trans ?_
  rw [Nat.cast_sum,Real.exp_add]
  calc
    _ ≤ ∑ _ : Fin s, Real.exp (Real.exp B) := Finset.sum_le_sum fun i _ =>
      (l1_le_exp_height _).trans (Real.exp_le_exp.mpr (h i))
    _ ≤ _ := by
      simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by linarith [Real.add_one_le_exp (s : ℝ)]) (by positivity)

/-- A fixed generator, or a coefficient extracted from a large minor.
Taking coefficients, inserting single graph coordinates and homogenizing
are allowed to decrease the norm. -/
def Column {n : ℕ} (w : Budget t) (A d : ℕ) (p : Forms n) :=
  height p ≤ A ∨ ∃ (u : ℕ) (M : Matrix (Fin (d+1)) (Fin (d+1)) (Forms u)),
    height p ≤ height M.det ∧ ∀ i j, ∃ P : Fin w.s → Forms u,
      M i j = ∑ k, P k ∧ ∀ k, w.input (height (P k))

def BorderEquation {n : ℕ} (w : Budget t) (A a d : ℕ) (p : Forms n) :=
  height p ≤ 1 ∨ ∃ k ≤ w.rows a d, ∃ (u : ℕ) (M : Matrix (Fin k) (Fin k) (Forms u)),
    height p ≤ height M.det ∧ ∀ i j, Column w A d (M i j)

theorem equation_height {n : ℕ} {w : Budget t} {p : Forms n}
    (h : BorderEquation w A a d p) : height p ≤ w.cutHeight A a d := by
  have he : 0 ≤ w.entry A d := by unfold Budget.entry; positivity
  unfold Budget.cutHeight
  rcases h with h | ⟨k,hk,u,M,hm,hcol⟩
  · have hr : (1 : ℝ) ≤ w.rows a d := by
      exact_mod_cast Nat.le_add_right 1 (SM_A1.L a d w.e)
    exact h.trans (le_add_of_le_of_nonneg (by nlinarith) (by positivity))
  refine hm.trans ((det_height M he ?_).trans (by gcongr))
  intro i j
  unfold Budget.entry
  rcases hcol i j with h | ⟨v,P,hp,hP⟩
  · exact h.trans ((le_add_of_nonneg_right (by positivity)).trans
      (le_add_of_nonneg_right (by positivity)))
  refine hp.trans ((det_height P (by positivity : 0 ≤ (w.s : ℝ) + Real.exp w.B) ?_).trans ?_)
  · intro i j
    obtain ⟨Q,hq,hs⟩ := hP i j
    rw [hq]
    exact pencil_height Q (fun k => w.small _ (hs k))
  push_cast
  exact add_le_add (le_add_of_nonneg_left (by positivity)) le_rfl

/-- Geometry for a single list of systems. The graph equations include
the cone quadrics. The root already lies on the cone, so those equations
do not add levels. -/
structure Cone (w : Budget t) (m A a d : ℕ) where
  geo : ChowGeometry (w.ambient m A a d)
  root : Horizontal (w.ambient m A a d)
  dim : (geo.N root).b ≤ m+w.s
  degree : (geo.N root).δ ≤ w.D A a d ^ m
  mac : Macaulay (geo.N root) w.s (w.mac m A a d)
  eqs : Set (Forms (w.ambient m A a d + 1))
  graph : AS_G1.zeros eqs ⊆ locus root
  shape : ∀ f ∈ eqs, (∃ n ≤ l d, f.IsHomogeneous n) ∧ BorderEquation w A a d f
  U : Set (Proj (w.ambient m A a d))
  openU : ∀ x ∈ U, ∀ y : Proj _, y.val ≤ x.val → y ∈ U
  dominates : Horizontal (w.ambient m A a d) → Prop

structure Pieces {w : Budget t} (W : Cone w m A a d) where
  V : Finset (Horizontal (w.ambient m A a d))
  E : Finset ℕ
  inside : ∀ v ∈ V, locus v ⊆ AS_G1.zeros W.eqs
  prime : ∀ p ∈ E, Nat.Prime p
  cover : ∀ x ∈ AS_G1.zeros W.eqs, (∃ v ∈ V, x ∈ locus v) ∨
    ∃ p ∈ E, x ∈ fibre (w.ambient m A a d) p
  cost : degreeCost W.geo.N V + primeCost E ≤ w.allowance m A a d

theorem cone_cover {w : Budget t} (W : Cone w m A a d) : Nonempty (Pieces W) := by
  have hb (f) (hf : f ∈ W.eqs) : ∃ n ≤ l d, f.IsHomogeneous n ∧ height f ≤ w.cutHeight A a d := by
    obtain ⟨⟨n,hn,hh⟩,h⟩ := W.shape f hf
    exact ⟨n,hn,hh,equation_height h⟩
  obtain ⟨V,E,tree,inside,prime,cover⟩ := (W.geo.localCuts W.eqs hb).cover W.root
  refine ⟨⟨V,E,inside,prime,fun x hx => cover x hx (W.graph hx),?_⟩⟩
  have hh : 0 ≤ w.cutHeight A a d := by unfold Budget.cutHeight Budget.entry; positivity
  have hd : ((W.geo.N W.root).δ : ℝ) ≤ (w.D A a d : ℝ)^m := by exact_mod_cast W.degree
  have hi : height (W.geo.N W.root).chow ≤ w.initial m A a d :=
    initial_height W.mac (W.geo.dim _)
  have hp := height_nonneg (W.geo.N W.root).chow
  have ho : 0 ≤ overhead (w.ambient m A a d) (w.cutHeight A a d) := by
    unfold overhead; positivity
  refine (cone_cutting tree (by unfold l; omega) hh (Nat.lt_succ_of_le W.dim)).trans ?_
  unfold Budget.allowance energy
  dsimp only
  gcongr

/-! ### Geometric samples and common traits -/

open AS_A3 (Point Equation IntersectionData)
open IsLocalRing

structure Form (K : Type) [CommRing K] (a d : ℕ) where
  e : ℕ
  M : SquareForms K a d

def rankOn {K : Type} [Field K] (points : Set (Fin (a+1) → K)) (M : SquareForms K a d) :=
  ∀ x ∈ points, (M.map (eval x)).rank = d

structure Listed (L : Catalogue a d e₀ B) {K : Type} [Field K]
    (points : Set (Fin (a+1) → K)) where
  index : Fin L.n
  param : Fin (L.sys index).s → K
  rank : rankOn points (member (L.sys index) param)

def Listed.form {L : Catalogue a d e₀ B} {K : Type} [Field K]
    {points : Set (Fin (a+1) → K)} (z : Listed L points) : Form K a d :=
  ⟨(L.sys z.index).e, member (L.sys z.index) z.param⟩

abbrev CharacteristicNumbers (K : Type) [CommRing K] (a d : ℕ) :=
  ∀ t : ℕ, (Fin t → Form K a d) → MvPolynomial (Fin t × Fin (d+1)) ℚ → ℚ

/-- A variable denotes the indicated component of the Chern character. -/
def pairWord (c : Fin (d+1)) (i j : Fin t) : MvPolynomial (Fin t × Fin (d+1)) ℚ :=
  X (i,c) * X (j,⟨d-c.val,by omega⟩)

/-- The generic cycle labels can be pairs of complementary cycles. The
pairing uses the lower component on the row and the upper on the column.
Degrees in the counting API are zero here because the list already filters
the allowed matrices. -/
structure Sampling (a d r : ℕ) where
  K : Type
  [field : Field K]
  [small : Countable K]
  [embedding : Algebra K ℂ]
  M₀ : ℕ
  positive : 0 < M₀
  openEq : Equation r
  nonzero : openEq ≠ 0
  above : ∀ p, Point r p → Type
  k : ℕ → Type
  [resField : ∀ p, Field (k p)]
  char : ∀ p, p.Prime → CharP (k p) p
  points : ∀ p u, above p u → Set (Fin (a+1) → k p)
  genericPoints : Set (Fin (a+1) → ℂ)
  generic : IntersectionData
  degree : ∀ z, generic.degree z = 0
  c : Fin (d+1)
  image : Form ℂ a d → generic.Cycle
  numbers : CharacteristicNumbers ℂ a d
  complexPair : ∀ t z, (∀ i : Fin t, rankOn genericPoints (z i).M) →
    ∀ i j, generic.pair (image (z i)) (image (z j)) = numbers t z (pairWord c i j)
  special : ∀ p u, above p u → CharacteristicNumbers (k p) a d
  pair : ∀ p u, above p u → Form (k p) a d → Form (k p) a d → ℚ
  specialPair : ∀ p u y t (z : Fin t → Form (k p) a d),
    (∀ i, rankOn (points p u y) (z i).M) →
    ∀ i j, pair p u y (z i) (z j) = special p u y t z (pairWord c i j)
  bounded : ∀ p u y, ∃ b : ℕ, ∀ {m l : ℕ} (z : Fin m → Form (k p) a d)
    (w : Fin l → Form (k p) a d), (Matrix.of fun i j => pair p u y (z i) (w j)).rank ≤ b

attribute [instance] Sampling.field Sampling.small Sampling.embedding Sampling.resField

variable (S : Sampling a d r) (L : Catalogue a d e₀ B)

def sampleSpace : AS_A3.Presentation d r where
  M := S.M₀
  positive := S.positive
  openEq := S.openEq
  nonzero := S.nonzero
  above := S.above
  generic := S.generic
  fibre p u y := {
    Cycle := Listed L (S.points p u y)
    degree := fun _ => 0
    pair := fun z w => S.pair p u y z.form w.form
    bounded := by
      obtain ⟨b,hb⟩ := S.bounded p u y
      exact ⟨b,fun z w => hb (Listed.form ∘ z) (Listed.form ∘ w)⟩ }

variable {S L} {p : ℕ} {u : Point r p} {y : S.above p u}

def liftForms {K : Type} [CommRing K] (z : Fin t → Listed L (S.points p u y))
    (v : ∀ i, Fin (L.sys (z i).index).s → K) : Fin t → Form K a d :=
  fun i => ⟨(L.sys (z i).index).e, member (L.sys (z i).index) (v i)⟩

/-- The trait may have a larger residue field. Comparison is made over a
common overfield, and only generic base change and local constancy of
intersection numbers on the trait are used. -/
structure Trait (z : Fin t → Listed L (S.points p u y))
    (R : Type) [CommRing R] [IsDomain R] [IsLocalRing R] where
  [countable : Countable (FractionRing R)]
  [extension : Algebra S.K (FractionRing R)]
  Ω : Type
  [field : Field Ω]
  ρ : ResidueField R →+* Ω
  ι : S.k p →+* Ω
  v : ∀ i, Fin (L.sys (z i).index).s → R
  specializes : ∀ i j, ρ (residue R (v i j)) = ι ((z i).param j)
  generic : Set (Fin (a+1) → FractionRing R)
  rank : ∀ i, rankOn generic (member (L.sys (z i).index) (algebraMap R (FractionRing R) ∘ v i))
  χ : PrimeSpectrum R → MvPolynomial (Fin t × Fin (d+1)) ℚ → ℚ
  locally : IsLocallyConstant χ
  special : χ ⊤ = S.special p u y t (Listed.form ∘ z)
  change : ∀ σ : FractionRing R →ₐ[S.K] ℂ,
    let Z := liftForms z fun i => σ ∘ algebraMap R (FractionRing R) ∘ v i
    (∀ i, rankOn S.genericPoints (Z i).M) ∧ χ ⊥ = S.numbers t Z

attribute [local instance] Trait.field

structure NormalChart (z : Fin t → Listed L (S.points p u y)) where
  C : Type
  [base : CommRing C]
  D : Type
  [ring : CommRing D]
  [domain : IsDomain D]
  [noeth : IsNoetherianRing D]
  [normal : IsIntegrallyClosed D]
  φ : C →+* D
  x : Ideal C
  closed : x.IsMaximal
  b : D
  nz : b ≠ 0
  nu : ¬ IsUnit b
  principal : x.map φ = Ideal.span {b}
  pullback : ∀ (P : Ideal D) [P.IsPrime], P ∈ (Ideal.span {b}).minimalPrimes →
    IsDiscreteValuationRing (Localization.AtPrime P) →
    (maximalIdeal (Localization.AtPrime P)).comap
      ((algebraMap D (Localization.AtPrime P)).comp φ) = x →
      Nonempty (Trait z (Localization.AtPrime P))

attribute [local instance] NormalChart.base NormalChart.ring NormalChart.domain
  NormalChart.noeth NormalChart.normal

theorem member_map {K U : Type} [CommRing K] [CommRing U] (φ : K →+* U)
    (D : IntegralSystem a d e₀ B) (x : Fin D.s → K) :
    (member D x).map (MvPolynomial.map φ) = member D (φ ∘ x) := by
  have h : φ.comp (Int.castRingHom K) = Int.castRingHom U := by ext n; simp
  ext i j : 1
  simp only [member,Matrix.map_apply,Matrix.of_apply,map_sum,map_mul,map_C,MvPolynomial.map_map,h,
    Function.comp_apply]

/-- Equality of the section maps after scalar extension identifies their
images on every chart, for any trivialization of the line bundle. -/
def SameImage {K : Type} [CommRing K] (M M' : SquareForms K a d) : Prop :=
  ∀ (T : Type) [CommRing T] (res : MvPolynomial (Fin (a+1)) K →+* T),
    LinearMap.range (M.map res).toLin' = LinearMap.range (M'.map res).toLin'

/-- One valuation, one embedding and the same list indices for every
member, with specialization of the entire matrices after base change. -/
def JointLift (z : Fin t → Listed L (S.points p u y)) : Prop :=
  ∃ (R : Type) (_ : CommRing R) (_ : IsDomain R) (_ : IsLocalRing R)
    (_ : IsDiscreteValuationRing R) (W : Trait z R),
    (∀ i, let M := (member (L.sys (z i).index) (W.v i)).map
              (MvPolynomial.map (W.ρ.comp (residue R)))
          let M' := (z i).form.M.map (MvPolynomial.map W.ι)
          M = M' ∧ SameImage M M') ∧
    letI := W.extension
    ∃ σ : FractionRing R →ₐ[S.K] ℂ,
      let Z := liftForms z fun i => σ ∘ algebraMap R (FractionRing R) ∘ W.v i
      (∀ i, rankOn S.genericPoints (Z i).M) ∧
      S.numbers t Z = S.special p u y t (Listed.form ∘ z)

theorem joint_of_chart {z : Fin t → Listed L (S.points p u y)} (U : NormalChart z) :
    JointLift z := by
  obtain ⟨P,hP,hmin,hR,hx⟩ := dvr_over_closed_point U.φ U.x U.closed U.nz U.nu U.principal
  obtain ⟨W⟩ := U.pullback P hmin hR hx
  let R := Localization.AtPrime P
  let : Countable (FractionRing R) := W.countable
  let : Algebra S.K (FractionRing R) := W.extension
  obtain ⟨σ⟩ := extend_complex_embedding S.K (FractionRing R)
  obtain ⟨hr,hχ⟩ := W.change σ
  refine ⟨R,inferInstance,inferInstance,inferInstance,hR,W,fun i => ?_,σ,hr,
    hχ.symm.trans ((W.locally.apply_eq_of_preconnectedSpace ⊥ ⊤).trans W.special)⟩
  dsimp only [Listed.form]
  rw [member_map,member_map]
  have eq : (W.ρ.comp (residue R)) ∘ W.v i = W.ι ∘ (z i).param := funext (W.specializes i)
  rw [eq]
  exact ⟨rfl,fun _ _ _ => rfl⟩

theorem JointLift.pairs {z : Fin t → Listed L (S.points p u y)} (h : JointLift z) :
    ∃ w : Fin t → S.generic.Cycle, ∀ i j, S.generic.pair (w i) (w j) =
      S.pair p u y (z i).form (z j).form := by
  obtain ⟨R,_,_,_,_,W,_,σ,hr,eq⟩ := h
  let Z := liftForms z fun i => σ ∘ algebraMap R (FractionRing R) ∘ W.v i
  refine ⟨S.image ∘ Z,fun i j => ?_⟩
  exact (S.complexPair _ Z hr i j).trans ((congrFun eq _).trans
    (S.specialPair _ _ _ _ (Listed.form ∘ z) (fun i => (z i).rank) i j).symm)

/-- The slicing and flat image data are for individual components only.
At a marked point of the open rank locus a normal chart is required only
on a dominating component through that point. -/
structure SampleCharts (S : Sampling a d r) (L : Catalogue a d e₀ B) (hB : 2 ≤ B)
    (W : ∀ j : Fin t → Fin L.n, Cone (tupleBudget L hB j) m A a d)
    (p : ℕ) [Fact p.Prime] where
  α : Type
  slices : AffineSlices α (Fin r) (ZMod p)
  π : ∀ j, Proj ((tupleBudget L hB j).ambient m A a d) → Option (Point r p)
  images : ∀ j v, locus v ⊆ AS_G1.zeros (W j).eqs → v.val ∈ (W j).U →
    ¬(W j).dominates v → ∃ T, Nonempty (AS_G2.ImageClosure slices T ((W j).geo.N v).δ) ∧
      ∀ x ∈ (W j).U ∩ locus v, ∀ u, π j x = some u → u ∈ T.biUnion slices.points
  marked : ∀ u ∈ (sampleSpace S L).samples p, ∀ y (z : Fin t → Listed L (S.points p u y)),
    let j := fun i => (z i).index
    ∃ x ∈ AS_G1.zeros (W j).eqs, x ∈ (W j).U ∧ π j x = some u ∧
      (∀ q : ℕ, q.Prime → x ∈ fibre _ q → q = p) ∧
      ∀ v, x ∈ locus v → v.val ∈ (W j).U ∩ AS_G1.zeros (W j).eqs →
        (W j).dominates v → Nonempty (NormalChart z)

def ArithmeticGeometry (S : Sampling a d r) (L : Catalogue a d e₀ B) (hB : 2 ≤ B) (m A t : ℕ) :=
  ∃ W : ∀ j : Fin t → Fin L.n, Cone (tupleBudget L hB j) m A a d,
    ∀ p [Fact p.Prime], ¬p ∣ S.M₀ → Nonempty (SampleCharts S L hB W p)

def Specializes (S : Sampling a d r) (L : Catalogue a d e₀ B) (t : ℕ) (C : ℝ) :=
  ∃ E : Finset ℕ, (∀ p ∈ E, Nat.Prime p) ∧ (∑ p ∈ E, Real.log p) ≤ Real.exp (C*B) ∧
  ∀ (p : ℕ) [Fact p.Prime], p ∉ E → ¬p ∣ S.M₀ →
    ∃ (α : Type) (Z : AffineSlices α (Fin r) (ZMod p)) (T : Finset α),
      (∀ i ∈ T, Z.dim i < r) ∧ ((∑ i ∈ T, Z.deg i : ℕ) : ℝ) ≤ Real.exp (C*B) ∧
      (r = 0 → T = ∅) ∧
      ∀ u ∈ (sampleSpace S L).samples p, u ∉ T.biUnion Z.points →
        ∀ y (z : Fin t → Listed L (S.points p u y)), JointLift z

theorem system_count (L : Catalogue a d e₀ B) (t : ℕ) :
    (Fintype.card (Fin t → Fin L.n) : ℝ) ≤ Real.exp (t * B) := by
  rw [Real.exp_nat_mul, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin,Nat.cast_pow]
  exact pow_le_pow_left₀ (by positivity) L.count _

/-- §6. The constants precede the budget and the integral catalogue.
The logarithmic mass counts each prime once even if it occurs in several
cuts or in several lists. -/
theorem theorem_arith (S : Sampling a d r) (e₀ m A t : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (B : ℝ) (hB : 2 ≤ B) (L : Catalogue a d e₀ B),
      (Fintype.card (Fin t → Fin L.n) : ℝ) ≤ Real.exp (t*B) ∧
      (ArithmeticGeometry S L hB m A t → Specializes S L t C) := by
  obtain ⟨C,hC,hcost⟩ := (Budget.allowance_bound m A a d t).2
  refine ⟨t+C+1,by positivity,fun B hB L => ⟨system_count L t,?_⟩⟩
  rintro ⟨W,charts⟩
  let V (j) := Classical.choice (cone_cover (W j))
  let E := Finset.univ.biUnion fun j => (V j).E
  have total : (∑ _ : Fin t → Fin L.n, Real.exp (C*B)) ≤ Real.exp ((t+C+1)*B) := by
    rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
    refine (mul_le_mul_of_nonneg_right (system_count L t) (Real.exp_pos _).le).trans ?_
    rw [← Real.exp_add,Real.exp_le_exp]
    linarith
  have hc (j) : degreeCost (W j).geo.N (V j).V + primeCost (V j).E ≤ Real.exp (C*B) :=
    (V j).cost.trans (hcost (tupleBudget L hB j))
  refine ⟨E,?_,?_,?_⟩
  · intro p hp
    obtain ⟨j,_,hj⟩ := Finset.mem_biUnion.mp hp
    exact (V j).prime _ hj
  · refine (AS_G2.union_primes _ _).trans ((Finset.sum_le_sum ?_).trans total)
    exact fun j _ => (le_add_of_nonneg_left (Finset.sum_nonneg fun _ _ =>
      Nat.cast_nonneg _)).trans (hc j)
  intro p hp hpe hm
  obtain ⟨D⟩ := charts p hm
  have project (j) := AS_G2.exceptional_sample_locus (V j).V (V j).E
    (fun v => ((W j).geo.N v).δ) (V j).inside (V j).cover (W j).U (W j).openU (D.π j)
    (W j).dominates D.slices (fun v hv => D.images j v ((V j).inside v hv))
  choose T hd he _ _ good using project
  have dim : ∀ i ∈ Finset.univ.biUnion T, D.slices.dim i < r := by
    intro i hi
    obtain ⟨j,_,hj⟩ := Finset.mem_biUnion.mp hi
    exact hd j i hj
  refine ⟨D.α,D.slices,Finset.univ.biUnion T,dim,?_,?_,?_⟩
  · refine (Nat.cast_le.mpr (AS_G2.union_degree _ T D.slices.deg)).trans ?_
    rw [Nat.cast_sum]
    refine (Finset.sum_le_sum ?_).trans total
    intro j _
    have hj : ((∑ i ∈ T j, D.slices.deg i : ℕ) : ℝ) ≤ degreeCost (W j).geo.N (V j).V := by
      unfold degreeCost
      rw [← Nat.cast_sum]
      exact Nat.cast_le.mpr (he j)
    exact hj.trans ((le_add_of_nonneg_right (Finset.sum_nonneg fun i _ =>
      Real.log_natCast_nonneg i)).trans (hc j))
  · exact fun hr => Finset.eq_empty_iff_forall_notMem.mpr fun i hi =>
      ((dim i hi).not_ge (by omega))
  intro u hu hgood y z
  let j := fun i => (z i).index
  obtain ⟨x,hx,hU,hπ,hchar,model⟩ := D.marked u hu y z
  have safe : u ∉ (T j).biUnion D.slices.points := by
    intro h
    obtain ⟨i,hi,hu'⟩ := Finset.mem_biUnion.mp h
    exact hgood (Finset.mem_biUnion.mpr
      ⟨i,Finset.mem_biUnion.mpr ⟨j,Finset.mem_univ _,hi⟩,hu'⟩)
  obtain ⟨v,_,hv,ho,hdom⟩ := good j u safe x hx hU hπ (by
    intro q hq hmem
    exact hpe (Finset.mem_biUnion.mpr ⟨j,Finset.mem_univ _,
      (hchar q ((V j).prime q hq) hmem) ▸ hq⟩))
  obtain ⟨U⟩ := model v hv ho hdom
  exact joint_of_chart U

/-- The upper bound needs only one tuple length. The two sides of the
minor use independently chosen members of the same catalogue. -/
theorem jumps_le (S : Sampling a d r) (L : Catalogue a d e₀ B) {C : ℝ}
    (spec : Specializes S L ((S.generic.rInf+1)+(S.generic.rInf+1)) C) :
    ∃ E : Finset ℕ, (∀ p ∈ E, Nat.Prime p) ∧ (∑ p ∈ E, Real.log p) ≤ Real.exp (C*B) ∧
    ∀ p : ℕ, p.Prime → p ∉ E → ¬p ∣ S.M₀ →
      (((sampleSpace S L).jumps 0 p).card : ℝ) ≤ Real.exp (C*B) * (p : ℝ)^(r-1) ∧
      (r = 0 → (sampleSpace S L).jumps 0 p = ∅) := by
  obtain ⟨E,hE,he,lifts⟩ := spec
  refine ⟨E,hE,he,fun p hp hpe hm => ?_⟩
  let : Fact p.Prime := ⟨hp⟩
  obtain ⟨α,Z,T,hd,hdeg,_,hl⟩ := lifts p hpe hm
  have eq : S.generic.rD 0 = S.generic.rInf := by
    obtain ⟨D,hD⟩ := S.generic.limit_attained
    obtain ⟨z,w,_,_,h⟩ := S.generic.minor hD.ge
    exact le_antisymm (S.generic.le_rInf _) (S.generic.le_of_minor
      (fun i => (S.degree (z i)).le) (fun i => (S.degree (w i)).le) h)
  have sub : (sampleSpace S L).jumps 0 p ⊆ T.biUnion Z.points := by
    intro u hu
    obtain ⟨hu,y,hj⟩ := Finset.mem_filter.mp hu
    change S.generic.rD 0 < _ at hj
    rw [eq] at hj
    by_contra hx
    let k := S.generic.rInf+1
    obtain ⟨z,w,_,_,hn⟩ := ((sampleSpace S L).fibre p u y).minor (Nat.succ_le_of_lt hj)
    let z₁ : Fin k → Listed L (S.points p u y) := z
    let w₁ : Fin k → Listed L (S.points p u y) := w
    obtain ⟨v,hv⟩ := (hl u hu hx y (Fin.append z₁ w₁)).pairs
    let Z' := v ∘ Fin.castAdd k
    let W' := v ∘ Fin.natAdd k
    have hvw : S.generic.matrix Z' W' = ((sampleSpace S L).fibre p u y).matrix z w := by
      ext i j
      have hh := hv (Fin.castAdd k i) (Fin.natAdd k j)
      rw [Fin.append_left z₁ w₁,Fin.append_right z₁ w₁] at hh
      exact hh
    have bad : k ≤ S.generic.rD 0 := S.generic.le_of_minor (z := Z') (w := W')
      (fun i => (S.degree _).le) (fun i => (S.degree _).le) (by rwa [hvw])
    exact Nat.not_succ_le_self _ (bad.trans_eq eq)
  obtain ⟨hc,hz⟩ := AS_A1.affine_sample_count Z T hd (le_refl _)
  refine ⟨?_,fun hr => Finset.eq_empty_iff_forall_notMem.mpr fun i hi => by
    have h := sub hi
    rw [hz hr] at h
    exact Finset.notMem_empty _ h⟩
  exact (Nat.cast_le.mpr ((Finset.card_le_card sub).trans hc)).trans
    (by rw [Nat.cast_mul,Nat.cast_pow]; exact mul_le_mul_of_nonneg_right hdeg (by positivity))

/-! ### Complementary degrees, exhaustion, and the lower bound -/

section Pairing
variable {V : Type} [AddCommGroup V] [Module ℚ V] [FiniteDimensional ℚ V]

/-- Identify the upper space with the lower one by inverse hard Lefschetz.
Only inclusion of the Lefschetz multiples in the upper algebraic image
is needed. The restricted pairing on algebraic classes can be degenerate. -/
structure Duality (X : IntersectionData) (V : Type) [AddCommGroup V] [Module ℚ V] where
  lo : X.Cycle → V
  hi : X.Cycle → V
  cup : LinearMap.BilinForm ℚ V
  perfect : cup.Nondegenerate
  pair : ∀ z w, X.pair z w = cup (lo z) (hi w)
  lefschetz : ∀ z, ∃ w, hi w = lo z

variable {X : IntersectionData} (D : Duality X V)

def Duality.rows {k : ℕ} (w : Fin k → X.Cycle) : V →ₗ[ℚ] (Fin k → ℚ) :=
  LinearMap.pi fun j => D.cup.flip (D.hi (w j))

omit [FiniteDimensional ℚ V] in
theorem Duality.rows_eq {k : ℕ} (z w : Fin k → X.Cycle) :
    (X.matrix z w).row = D.rows w ∘ (D.lo ∘ z) := by
  funext i j
  exact D.pair _ _

theorem complementary_rank :
    X.rInf ≤ Module.finrank ℚ V ∧ (AS_A3.RHC X D.lo ↔ X.rInf = Module.finrank ℚ V) := by
  obtain ⟨d,hd⟩ := X.limit_attained
  obtain ⟨z,w,_,_,hdet⟩ := X.minor hd.ge
  have hi : LinearIndependent ℚ (X.matrix z w).row := Matrix.linearIndependent_rows_of_det_ne_zero hdet
  rw [D.rows_eq] at hi
  have hz := LinearIndependent.of_comp (D.rows w) hi
  have le : X.rInf ≤ Module.finrank ℚ V := by simpa using hz.fintype_card_le_finrank
  refine ⟨le,fun h => le_antisymm le ?_,fun he => ?_⟩
  · obtain ⟨a,ha⟩ := IntersectionData.select_independent (k := Module.finrank ℚ V) D.lo
      (by rw [show Submodule.span ℚ (Set.range D.lo) = ⊤ from h,finrank_top])
    choose b hb using fun i => D.lefschetz (a i)
    have hs := ha.span_eq_top_of_card_eq_finrank' (Fintype.card_fin _)
    have inj : Function.Injective (D.rows b) := by
      apply (injective_iff_map_eq_zero _).mpr
      intro x hx
      apply D.perfect.1 x
      intro y
      have hle : Submodule.span ℚ (Set.range (D.lo ∘ a)) ≤ LinearMap.ker (D.cup x) := by
        apply Submodule.span_le.mpr
        rintro _ ⟨i,rfl⟩
        change D.cup x (D.lo (a i)) = 0
        rw [← hb]
        exact congrFun hx i
      exact hle (by rw [hs]; trivial : y ∈ Submodule.span ℚ (Set.range (D.lo ∘ a)))
    have lin : LinearIndependent ℚ (X.matrix a b).row := by
      rw [D.rows_eq]
      exact ha.map' _ (LinearMap.ker_eq_bot.mpr inj)
    let n := Finset.univ.sup (X.degree ∘ a) + Finset.univ.sup (X.degree ∘ b)
    have h1 : X.small n a := fun i =>
      (Finset.le_sup (f := X.degree ∘ a) (Finset.mem_univ i)).trans (Nat.le_add_right ..)
    have h2 : X.small n b := fun i =>
      (Finset.le_sup (f := X.degree ∘ b) (Finset.mem_univ i)).trans (Nat.le_add_left ..)
    have hle := (X.le_rD h1 h2).trans (X.le_rInf _)
    rwa [lin.rank_matrix,Fintype.card_fin] at hle
  · have hs := hz.span_eq_top_of_card_eq_finrank' ((Fintype.card_fin _).trans he)
    exact top_unique (hs ▸ (Submodule.span_mono (R := ℚ) (Set.range_comp_subset_range z D.lo) :
      Submodule.span ℚ (Set.range (D.lo ∘ z)) ≤ Submodule.span ℚ (Set.range D.lo)))

omit [FiniteDimensional ℚ V] in
/-- Re-select a full minor after replacing a spanning family on one side. -/
theorem reselect {ι : Type} {k : ℕ} (f : V →ₗ[ℚ] (Fin k → ℚ)) (z : Fin k → V) (g : ι → V)
    (hz : LinearIndependent ℚ (f ∘ z)) (hg : ∀ i, z i ∈ Submodule.span ℚ (Set.range g)) :
    ∃ a : Fin k → ι, LinearIndependent ℚ ((f ∘ g) ∘ a) := by
  have le : Submodule.span ℚ (Set.range (f ∘ z)) ≤ Submodule.span ℚ (Set.range (f ∘ g)) := by
    rw [Set.range_comp f g, ← Submodule.map_span]
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    exact ⟨_,hg i,rfl⟩
  apply IntersectionData.select_independent
  simpa only [finrank_span_eq_card hz,Fintype.card_fin] using Submodule.finrank_mono le

omit [FiniteDimensional ℚ V] in
theorem spanning_minor {ι : Type} (image : ι → X.Cycle)
    (lo : ∀ z, D.lo z ∈ Submodule.span ℚ (Set.range (D.lo ∘ image)))
    (hi : ∀ z, D.hi z ∈ Submodule.span ℚ (Set.range (D.hi ∘ image))) :
    ∃ z w : Fin X.rInf → ι, (X.matrix (image ∘ z) (image ∘ w)).det ≠ 0 := by
  obtain ⟨d,hd⟩ := X.limit_attained
  obtain ⟨z,w,_,_,hdet⟩ := X.minor hd.ge
  have hr : LinearIndependent ℚ (X.matrix z w).row := Matrix.linearIndependent_rows_of_det_ne_zero hdet
  rw [D.rows_eq] at hr
  obtain ⟨a,ha⟩ := reselect (D.rows w) (D.lo ∘ z) (D.lo ∘ image) hr (fun _ => lo _)
  have hu : IsUnit (X.matrix (image ∘ a) w) := by
    apply Matrix.linearIndependent_rows_iff_isUnit.mp
    rw [D.rows_eq]
    exact ha
  let f : V →ₗ[ℚ] (Fin X.rInf → ℚ) := LinearMap.pi fun i => D.cup (D.lo (image (a i)))
  have cols (v : Fin X.rInf → X.Cycle) :
      (X.matrix (image ∘ a) v).col = f ∘ (D.hi ∘ v) := by
    funext j i
    exact D.pair _ _
  have hc := Matrix.linearIndependent_cols_iff_isUnit.mpr hu
  rw [cols] at hc
  obtain ⟨b,hb⟩ := reselect f (D.hi ∘ w) (D.hi ∘ image) hc (fun _ => hi _)
  refine ⟨a,b,((Matrix.isUnit_iff_isUnit_det _).mp ?_).ne_zero⟩
  apply Matrix.linearIndependent_cols_iff_isUnit.mp
  rw [cols]
  exact hb

def Full {K : Type} [Field K] (points : Set (Fin (a+1) → K)) (e₀ : ℕ) (z : Form K a d) :=
  e₀ ≤ z.e ∧ (∀ i j, (z.M i j).IsHomogeneous z.e) ∧ rankOn points z.M

abbrev ComplexMember (S : Sampling a d r) (e₀ : ℕ) :=
  {z : Form ℂ a d // Full S.genericPoints e₀ z}

def imageClass (S : Sampling a d r) (e₀ : ℕ) : ComplexMember S e₀ → S.generic.Cycle :=
  fun z => S.image z.val

/-- Riemann--Roch and the image of a sum of d line bundles, in a single
codimension. The two codimensions can use different charts and readings. -/
structure Conversion (S : Sampling a d r) (e₀ c : ℕ) (cl : S.generic.Cycle → V) where
  H : Type
  [ring : CommRing H]
  [alg : Algebra ℚ H]
  g : Charts ℂ H a d
  read : H →ₗ[ℚ] V
  positive : 0 < c
  rr : ∀ z, ∃ β k, k ≠ 0 ∧ Pure g c β k ∧ read β = cl z
  image : ∀ G e M, e₀ ≤ e → ImageBundle g.g G e M →
    rankOn S.genericPoints M ∧ read (g.g.ch c (g.g.cls G)) = cl (S.image ⟨e,M⟩)
  line : ∃ (z : ComplexMember S e₀) (b : ℚ), read (g.g.pol^c) = b • cl (imageClass S e₀ z)

attribute [local instance] Conversion.ring Conversion.alg

omit [FiniteDimensional ℚ V] in
theorem Conversion.span {cl : S.generic.Cycle → V} (G : Conversion S e₀ c cl)
    (z : S.generic.Cycle) : cl z ∈ Submodule.span ℚ (Set.range (cl ∘ imageClass S e₀)) := by
  obtain ⟨β,k,hk,hp,heq⟩ := G.rr z
  obtain ⟨U,M,e,he,im,v,hv⟩ := convert_pure G.g G.positive hk hp e₀
  obtain ⟨hr,hi⟩ := G.image U e M he im
  obtain ⟨p,b,hb⟩ := G.line
  rw [← heq,hv,map_add,map_smul,map_smul,hi,hb]
  exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span
    ⟨⟨⟨e,M⟩,he,im.2.1,hr⟩,rfl⟩))
    (Submodule.smul_mem _ _ (Submodule.smul_mem _ _ (Submodule.subset_span ⟨p,rfl⟩)))

end Pairing

/-- Connected incidence chart for a fixed complex tuple. The geometric
spreading input is only for points defined over a finite extension of
the function field. The polynomial cuts out the omitted fixed locus. -/
structure Spread {S : Sampling a d r} (z : Fin t → ComplexMember S e₀) where
  T : Type
  [ring : CommRing T]
  [domain : IsDomain T]
  [algebra : Algebra S.K T]
  [finite : Algebra.FiniteType S.K T]
  x : PrimeSpectrum T
  pair : PrimeSpectrum T → Fin t → Fin t → ℚ
  locally : IsLocallyConstant pair
  complex : ∀ i j, pair x i j =
    S.generic.pair (imageClass S e₀ (z i)) (imageClass S e₀ (z j))
  spread : ∀ (q : Ideal T) (hq : q.IsMaximal), Module.Finite S.K (T ⧸ q) →
    ∃ g : Equation r, g ≠ 0 ∧ ∀ p : ℕ, p.Prime → ¬p ∣ S.M₀ →
      ∀ u, ¬AS_A3.vanishes S.openEq p u → ¬AS_A3.vanishes g p u → ∀ y : S.above p u,
        ∃ w : Fin t → Form (S.k p) a d,
          (∀ i, Full (S.points p u y) e₀ (w i) ∧ (w i).e = (z i).val.e) ∧
          ∀ i j, S.pair p u y (w i) (w j) = pair ⟨q,hq.isPrime⟩ i j

attribute [local instance] Spread.ring Spread.domain Spread.algebra Spread.finite

def Exhaustive {B : ℝ → ℝ} (L : ∀ P, Catalogue a d e₀ (B P)) :=
  ∀ e ≥ e₀, ∀ᶠ P in atTop, ∃ i : Fin (L P).n, ((L P).sys i).e = e ∧
    ∀ (K : Type) [Field K] (M : SquareForms K a d), (∀ i j, (M i j).IsHomogeneous e) →
      ∃ v, member ((L P).sys i) v = M

section Rank
open AS_A3 (vanishes reduce primes mem_primes)
variable {V : Type} [AddCommGroup V] [Module ℚ V] [FiniteDimensional ℚ V]
  (S : Sampling a d r) (D : Duality S.generic V)
  (low : Conversion S e₀ S.c.val D.lo) (high : Conversion S e₀ (d-S.c.val) D.hi)
  (geo : ∀ t (z : Fin t → ComplexMember S e₀), Nonempty (Spread z))
  {B : ℝ → ℝ} (L : ∀ P, Catalogue a d e₀ (B P)) (exh : Exhaustive L)

include low high geo exh in
omit [FiniteDimensional ℚ V] in
theorem spread_minor :
    ∃ g : Equation r, g ≠ 0 ∧ ∀ᶠ P in atTop,
      ∀ p : ℕ, p.Prime → ¬p ∣ S.M₀ → ∀ u ∈ (sampleSpace S (L P)).samples p,
        ¬vanishes g p u → ∀ y, S.generic.rInf ≤ ((sampleSpace S (L P)).fibre p u y).rD 0 := by
  obtain ⟨z,w,hdet⟩ := spanning_minor D (imageClass S e₀) low.span high.span
  let k := S.generic.rInf
  let v : Fin (k+k) → ComplexMember S e₀ := Fin.append z w
  obtain ⟨T⟩ := geo _ v
  obtain ⟨q,hq⟩ := Ideal.exists_maximal T.T
  let := Ideal.Quotient.field q
  obtain ⟨g,hg,h⟩ := T.spread q hq (finite_of_finite_type_of_isJacobsonRing S.K (T.T ⧸ q))
  refine ⟨g,hg,?_⟩
  filter_upwards [eventually_all.mpr fun i => exh (v i).val.e (v i).property.1] with P hall
  intro p hp hm u hu hgu y
  let : Fact p.Prime := ⟨hp⟩
  rw [(sampleSpace S (L P)).samples_eq hm] at hu
  obtain ⟨f,hf,hpair⟩ := h p hp hm u (Finset.mem_filter.mp hu).2 hgu y
  have rep (i) : ∃ M : Listed (L P) (S.points p u y), M.form = f i := by
    obtain ⟨j,hj,hfull⟩ := hall i
    obtain ⟨⟨_,hom,hr⟩,he⟩ := hf i
    obtain ⟨param,eq⟩ := hfull (S.k p) (f i).M (he ▸ hom)
    refine ⟨⟨j,param,by rwa [eq]⟩,?_⟩
    simp only [Listed.form,eq,hj,← he]
  choose M hM using rep
  let left := M ∘ Fin.castAdd k
  let right := M ∘ Fin.natAdd k
  have mat : ((sampleSpace S (L P)).fibre p u y).matrix left right =
      S.generic.matrix (imageClass S e₀ ∘ z) (imageClass S e₀ ∘ w) := by
    ext i j
    change S.pair p u y (M (Fin.castAdd k i)).form (M (Fin.natAdd k j)).form = _
    rw [hM,hM,hpair,T.locally.apply_eq_of_preconnectedSpace _ T.x,T.complex]
    simp only [v,Fin.append_left,Fin.append_right]
    rfl
  exact ((sampleSpace S (L P)).fibre p u y).le_of_minor (z := left) (w := right)
    (fun _ => le_rfl) (fun _ => le_rfl) (by rwa [mat])

theorem subpower {C K ε : ℝ} (hK : 0 < K) (he : 0 < ε) (growth : B =o[atTop] Real.log) :
    ∀ᶠ P : ℝ in atTop, K * Real.exp (C*B P) / P ≤ P^((-1 : ℝ)+ε) := by
  have hc := (growth.const_mul_left C).bound (half_pos he)
  filter_upwards [eventually_gt_atTop 1,hc,Real.tendsto_log_atTop.eventually
    (eventually_ge_atTop (Real.log K / (ε/2)))] with P hp hw h
  have hp0 := zero_lt_one.trans hp
  have hlog := (div_le_iff₀ (half_pos he)).mp h
  simp only [Real.norm_eq_abs,abs_of_pos (Real.log_pos hp)] at hw
  have hmul := (le_abs_self _).trans hw
  rw [show -1+ε = ε-1 by ring,Real.rpow_sub hp0,Real.rpow_one]
  apply div_le_div_of_nonneg_right _ hp0.le
  rw [← Real.exp_log hK,← Real.exp_add,Real.rpow_def_of_pos hp0,Real.exp_le_exp]
  linarith

/-- The two columns of the estimate are the logarithmic prime mass and
the degree loss on every other prime. Samples are pairs, counted once. -/
def RareFailure (S : Sampling a d r) (L : ∀ P, Catalogue a d e₀ (B P)) :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ P : ℝ in atTop,
    0 < (sampleSpace S (L P)).sampleCount P ∧
    (sampleSpace S (L P)).fraction 0 P ≤ P^((-1 : ℝ)+ε)

include low high geo exh in
omit [FiniteDimensional ℚ V] in
theorem rare_failure (m A : ℕ) (diverges : Tendsto B atTop atTop)
    (growth : B =o[atTop] Real.log)
    (arith : ∀ P (hP : 2 ≤ B P), ArithmeticGeometry S (L P) hP m A
      ((S.generic.rInf+1)+(S.generic.rInf+1))) : RareFailure S L := by
  obtain ⟨g,hg,hlo⟩ := spread_minor S D low high geo L exh
  obtain ⟨C,hC,h⟩ := theorem_arith S e₀ m A ((S.generic.rInf+1)+(S.generic.rInf+1))
  let K := 2 * 2^r * (1 + (g.totalDegree : ℝ) + AS_A3.primeLoss)
  have hk : 0 < K := by
    have := AS_A3.primeLoss_pos
    unfold K
    positivity
  intro ε hε
  have ht : Tendsto (fun P : ℝ => ⌊P⌋₊) atTop atTop := tendsto_nat_floor_atTop
  filter_upwards [eventually_gt_atTop 1, AS_A3.dyadic_chebyshev, hlo,
    diverges.eventually (eventually_ge_atTop 2),subpower (C := C) hk hε growth,
    ht.eventually (eventually_gt_atTop S.M₀),
    ht.eventually (eventually_ge_atTop (2*S.openEq.totalDegree)),
    ht.eventually_forall_ge_atTop (AS_A3.eventually_reduce_ne_zero S.openEq S.nonzero),
    ht.eventually_forall_ge_atTop (AS_A3.eventually_reduce_ne_zero g hg)]
    with P hp hpr lower hb hsmall hM hdeg ho hred
  obtain ⟨E,hE,he,hj⟩ := jumps_le S (L P) ((h _ hb (L P)).2 (arith P hb))
  let F := sampleSpace S (L P)
  have hB : 1 ≤ Real.exp (C*B P) := Real.one_le_exp (mul_nonneg hC.le (by linarith))
  have le (p : ℕ) (h : p ∈ primes P) : ⌊P⌋₊ ≤ p := Nat.floor_le_of_le (mem_primes.mp h).1.1
  have hm (p : ℕ) (h : p ∈ primes P) : ¬p ∣ S.M₀ :=
    fun hd => (hM.trans_le (le p h)).not_ge (Nat.le_of_dvd S.positive hd)
  suffices 0 < F.sampleCount P ∧ F.fraction 0 P ≤ K * Real.exp (C*B P) / P from
    ⟨this.1,this.2.trans hsmall⟩
  refine AS_A3.finite_fraction_bound F 0 hp hpr E hE _ hB he g.totalDegree ?_ ?_
  · intro p h
    let : Fact p.Prime := ⟨(mem_primes.mp h).2⟩
    exact ⟨F.samples_ge (hm p h) (ho p (le p h)) (hdeg.trans (le p h)),F.samples_le (hm p h)⟩
  · intro p h hpe
    have hprime := (mem_primes.mp h).2
    let : Fact p.Prime := ⟨hprime⟩
    exact F.failures_le 0 g (hred p (le p h)) (lower p hprime (hm p h))
      _ (zero_le_one.trans hB) (hj p hprime hpe (hm p h))

include low high geo exh in
/-- §6, rank test. A failure means *some* geometric fibre has the wrong
rank. The witness event asks for at least one fibre and counts the sample
only once. The value 0 is the dummy cutoff in the already filtered space. -/
theorem cor_ranktest (m A : ℕ) (diverges : Tendsto B atTop atTop)
    (growth : B =o[atTop] Real.log)
    (arith : ∀ P (hP : 2 ≤ B P), ArithmeticGeometry S (L P) hP m A
      ((S.generic.rInf+1)+(S.generic.rInf+1)))
    (surj : ∀ P, AS_G2.SurjectiveSamples (sampleSpace S (L P))) :
    RareFailure S L ∧ (AS_A3.RHC S.generic D.lo ↔
      ∃ ε : ℝ, 0 < ε ∧ ∃ᶠ P : ℝ in atTop, 0 < (sampleSpace S (L P)).sampleCount P ∧
        P^((-1 : ℝ)+ε) ≤ AS_G2.witnessFraction (sampleSpace S (L P)) (Module.finrank ℚ V) 0 P) := by
  have rare := rare_failure S D low high geo L exh m A diverges growth arith
  obtain ⟨hle,hiff⟩ := complementary_rank D
  refine ⟨rare,hiff.trans ?_⟩
  constructor
  · intro he
    refine ⟨1/2,by norm_num,Eventually.frequently ?_⟩
    have ht : Tendsto (fun P : ℝ => P^((-1 : ℝ)+1/2)) atTop (nhds 0) :=
      (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1/2)).congr'
        (Eventually.of_forall fun P => by norm_num)
    filter_upwards [rare (1/2) (by norm_num),ht.eventually
      (gt_mem_nhds (by norm_num : (0 : ℝ) < 1/2))] with P hp hs
    refine ⟨hp.1,?_⟩
    have hc := AS_G2.witness_complement _ (surj P) he 0 P hp.1
    linarith [hp.2]
  · rintro ⟨ε,hε,hfreq⟩
    by_contra hne
    obtain ⟨P,⟨hp,hw⟩,⟨_,hf⟩,hP⟩ := (hfreq.and_eventually
      ((rare (ε/2) (half_pos hε)).and (eventually_gt_atTop 1))).exists
    exact (Real.rpow_lt_rpow_of_exponent_lt hP
      (show (-1 : ℝ)+ε/2 < -1+ε by linarith)).not_ge
      (hw.trans ((AS_G2.witnesses_exceptional (sampleSpace S (L P))
        (hle.lt_of_ne hne) 0 P hp).trans hf))

end Rank

/-! ### Interface to the low-cost test on elliptic powers -/

section Cover
variable {K Q : Type} [Field K] [AddCommGroup Q] [Module K Q]
  {H : ℕ → Type} [∀ p, CommRing (H p)] [∀ p, Algebra K (H p)]

/-- In sample dimension zero the union of exceptional components is
empty. A single prime set suffices for the whole catalogue. The link to
the old space is the comparison on a trait for an individual matrix. -/
theorem zero_dimensional_cover (S : Sampling a d 0) (L : Catalogue a d e₀ B)
    (E : ∀ p, Reduction K (S.k p) (H p) a d) (sp : ∀ p, Q →ₗ[K] H p) (good : ℕ → Prop)
    {C : ℝ} (hC : 0 ≤ C) (hB : 2 ≤ B) (spec : Specializes S L 1 C)
    (ok : ∀ p, good p → Nat.Prime p ∧ ¬p ∣ S.M₀)
    (pack : ∀ p, good p → ∀ e M, Admissible (E p) e M → matrixCost M e ≤ B →
      ∃ u ∈ (sampleSpace S L).samples p, ∃ y, ∃ z : Listed L (S.points p u y), z.form = ⟨e,M⟩)
    (compare : ∀ p, good p → ∀ u y (z : Listed L (S.points p u y)),
      JointLift (fun _ : Fin 1 => z) →
        (E p).character z.form.e z.form.M ∈ LinearMap.range (sp p)) :
    ArithmeticCover E sp good C B := by
  obtain ⟨bad,_,mass,h⟩ := spec
  refine ⟨1,fun _ => bad,?_,fun _ => mass,?_⟩
  · simpa using Real.one_le_exp (mul_nonneg hC (by linarith : 0 ≤ B))
  intro p hp e M had hc
  refine ⟨0,fun safe => ?_⟩
  let : Fact p.Prime := ⟨(ok p hp).1⟩
  obtain ⟨α,Z,T,_,_,hz,hz'⟩ := h p safe (ok p hp).2
  obtain ⟨u,hu,y,z,eq⟩ := pack p hp e M had hc
  have old := compare p hp u y z (hz' u hu (by simp [hz rfl]) y (fun _ => z))
  rw [eq] at old
  exact old

variable {L : ℕ → Type} [∀ p, Field (L p)]

theorem cost_floor (E : Reduction K (L p) (H p) a d) (hd : 0 < d) (points : E.points.Nonempty)
    {M : SquareForms (L p) a d} (had : Admissible E e M) : 1/2 ≤ matrixCost M e := by
  have occ : 1 ≤ occurrences M := by
    by_contra! hz
    have hzero : M = 0 := by
      ext i j : 1
      have h : (M i j).support.card ≤ occurrences M :=
        (Finset.single_le_sum (f := fun k => (M i k).support.card)
          (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)).trans
        (Finset.single_le_sum (f := fun l => ∑ k, (M l k).support.card)
          (fun _ _ => Nat.zero_le _) (Finset.mem_univ i))
      exact support_eq_empty.mp (Finset.card_eq_zero.mp (by omega))
    obtain ⟨x,hx⟩ := points
    have hr := had.2.2 x hx
    have heq : M.map (eval x) = 0 := by ext; simp [hzero]
    rw [heq,Matrix.rank_zero] at hr
    omega
  have hl : 1/2 ≤ Real.log ((e : ℝ)+2) :=
    (by linarith [Real.log_two_gt_d9] : 1/2 ≤ Real.log 2).trans
      (Real.log_le_log (by norm_num) (by simp))
  exact hl.trans (le_mul_of_one_le_left (by linarith) (by exact_mod_cast occ))

/-- Extend the §6 quantifier B ≥ 2 to the B ≥ 0 needed in theorem_ell_low.
Admissible matrices cost at least 1/2, so raising small budgets to 2
costs a factor of at most four in the exponent. -/
theorem all_budgets (E : ∀ p, Reduction K (L p) (H p) a d) (sp : ∀ p, Q →ₗ[K] H p)
    (good : ℕ → Prop) (hd : 0 < d) (points : ∀ p, good p → (E p).points.Nonempty)
    {C : ℝ} (hC : 0 < C) (cover : ∀ B ≥ 2, ArithmeticCover E sp good C B) :
    ∀ B ≥ 0, ArithmeticCover E sp good (4*C) B := by
  intro B hB
  by_cases hb : 1/2 ≤ B
  · obtain ⟨n,bad,hn,he,hs⟩ := cover (max 2 B) (le_max_left ..)
    have h : Real.exp (C * max 2 B) ≤ Real.exp (4*C*B) := by
      rw [Real.exp_le_exp,show 4*C*B = C*(4*B) by ring]
      exact mul_le_mul_of_nonneg_left (max_le (by linarith) (by linarith)) hC.le
    exact ⟨n,bad,hn.trans h,fun i => (he i).trans h,fun p hp e M ha hm =>
      hs p hp e M ha (hm.trans (le_max_right ..))⟩
  refine ⟨0,Fin.elim0,by simp [(Real.exp_pos _).le],fun i => i.elim0,?_⟩
  intro p hp e M ha hm
  exact (hb ((cost_floor (E p) hd (points p hp) ha).trans hm)).elim

end Cover

end Proofs.SparseCycleMatrices.SM_G1
