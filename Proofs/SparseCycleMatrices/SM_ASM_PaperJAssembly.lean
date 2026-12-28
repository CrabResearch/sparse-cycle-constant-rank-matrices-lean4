import Proofs.SparseCycleMatrices.SM_A1_ImageBundleAndDegreeBounds
import Proofs.SparseCycleMatrices.SM_A2_OneStepTwistPrymAndEll
import Proofs.SparseCycleMatrices.SM_G1_MainFiniteArithAndRankTest

/-!
# Paper J. Sparse cycle matrices

The four statements below keep the geometric inputs of the individual
results explicit. The complex test uses coefficient width. The elliptic
test counts monomial occurrences, with a separate budget for the integral
catalogue used to specialize them.
-/

noncomputable section
namespace Proofs.SparseCycleMatrices.SM_ASM

open SM_A1 SM_A2 SM_G1 Proofs.ArithSpecRanks
open Filter Asymptotics MvPolynomial
open scoped Classical Matrix TensorProduct ENNReal

/-! ## §§1–4. Image bundles, incidence equations and the jet test -/

/-- In the graph bounds we retain the positive base dimension of the
paper (1 ≤ b ≤ m). In particular q is positive even for a pencil of
width zero. In the family statements positivity is already part of F. -/
structure FoundationsAndMain : Prop where
  conversion : ∀ {a d c : ℕ} {K R V H B U : Type} [CommRing K] [CommRing R]
    [AddCommGroup V] [CommRing H] [Algebra ℚ H] (g : BundleData K R V H B U a d),
    0 < c → ∀ (Fp Fm : B) (β : H) (k : ℤ), k ≠ 0 → ∀ e₀ : ℕ,
    (∀ i < c, g.ch i (g.cls Fp - g.cls Fm) = 0) →
    g.ch c (g.cls Fp - g.cls Fm) = (k : ℚ) • β →
    ∃ (F : B) (M : SquareForms K a d) (e r b t : ℕ), e₀ ≤ e ∧ ImageBundle g F e M ∧
      g.ch c (g.cls F) = (k : ℚ) • β + correction r (b+t) c • g.pol^c ∧
      ∃ u v : ℚ, u ≠ 0 ∧ β = u • g.ch c (g.cls F) + v • g.pol^c
  equations : ∀ {m s a d A e₀ e : ℕ} {K : Type} [Field K]
    (P : Presentation K m s a d A e₀ e) (M : Fin s → SquareForms K a d)
    (Y : FibreGeometry K m s a), e₀ ≤ e → (∀ j i k, (M j i k).IsHomogeneous e) →
    (∀ z, (largeMinor m M z).IsHomogeneous ((d+1)*e)) ∧
    (SM_A1.equations P M).Finite ∧
    (∀ p ∈ SM_A1.equations P M, Bidegree p (D_e A a d e) (d+1)) ∧
    1 ≤ D_e A a d e ∧ D_e A a d e ≤ C₀ A a d * (e+2)^C₀ A a d ∧
    (∀ {T : Type} [CommRing T] (φ : Bi K m s →+* T),
      (∀ p ∈ SM_A1.equations P M, φ p = 0) ↔ LargeVanish P M φ) ∧
    IsClosed (PrimeSpectrum.zeroLocus (SM_A1.equations P M)) ∧ IsOpen (smallCover M Y) ∧
    constantRank P M Y = PrimeSpectrum.zeroLocus (SM_A1.equations P M) ∩ smallCover M Y
  radical : ∀ {m s d D : ℕ} {K : Type} [Field K] [Infinite K],
    0 < m → GraphGeometry K m s D → 1 ≤ D → ∀ E : Set (Bi K m s),
    (∀ p ∈ E, Bidegree p D (d+1)) →
    0 < q m s D ∧
    (∑ Q ∈ components (graphIdeal D E), projectiveDegree Q) ≤ R m s d D ∧
    (graphIdeal D E).radical ^ radicalExponent m s d D ≤ graphIdeal D E ∧
    (Ideal.span E).radical ^ radicalExponent m s d D ≤ Ideal.span E ∧
    ∀ (S : Submonoid (Bi K m s)) {B : Type} [CommRing B] [Algebra (Bi K m s) B]
      [IsLocalization S B] (f : B),
      f ∈ ((Ideal.span E).map (algebraMap (Bi K m s) B)).radical →
      f ^ radicalExponent m s d D ∈ (Ideal.span E).map (algebraMap (Bi K m s) B)
  jet : ∀ {m s a d A e₀ e : ℕ} {K T : Type} [Field K] [Infinite K] [CommRing T],
    0 < m → ∀ (P : Presentation K m s a d A e₀ e) (M : Fin s → SquareForms K a d),
    e₀ ≤ e → GraphGeometry K m s (D_e A a d e) →
    ∀ φ : Bi K m s →+* T, LargeVanish P M φ →
    ∀ p : Ideal (GraphRing K m s (D_e A a d e)), p.IsPrime →
    (∀ u ∉ p, IsUnit (φ (graphMap K m s (D_e A a d e) u))) →
    let D := D_e A a d e
    let through := (components (graphIdeal D (SM_A1.equations P M))).filter (fun Q => Q ≤ p)
    0 < q m s D ∧ (∑ Q ∈ through, projectiveDegree Q) ≤ R m s d D ∧
    ∀ f : GraphRing K m s D, (∀ Q ∈ through, f ∈ Q) →
      φ (graphMap K m s D f) ^ radicalExponent m s d D = 0
  onestep : ∀ {m b a d A e₀ e N h : ℕ} {T Z H Y : Type} [CommRing T] [Algebra ℂ T]
    [IsLocalRing T] [AddCommGroup Z] [Module T Z] [AddCommGroup H] [Module ℚ H]
    [AddCommGroup Y] [Module ℚ Y] (M : SquareForms T a d),
    0 < m → ∀ hh : 0 < h, (∀ i j, (M i j).IsHomogeneous e) →
    ∀ P : Presentation ℂ m (width ℂ M e) a d A e₀ e, e₀ ≤ e →
    GraphGeometry ℂ m (width ℂ M e) (D_e A a d e) →
    LinearProjection (GraphVars m (width ℂ M e) (D_e A a d e)) b →
    ∀ x : Fin m → T, (∀ f ∈ P.base, eval₂Hom (algebraMap ℂ T) x f = 0) →
    ∀ res : (Row a d e → T) →ₗ[T] Z,
    LinearMap.ker res = columns (P.G.map (eval₂Hom (algebraMap ℂ T) x)) →
    LargeOnJet M e res → ∀ (z : Fin b → Fin m → ℂ) (centre lam : Fin b → ℂ),
    LinearIndependent ℚ lam → ∀ π : Series →ₐ[ℂ] T, (∀ g, π g = 0 → PowerSeries.X ^ N ∣ g) →
    (∀ j, (∑ i, algebraMap ℂ T (z j i) * x i) - algebraMap ℂ T (centre j - 1) =
      π (PowerSeries.expand h hh.ne' (wave (lam j)))) →
    ∀ points : Set (Fin (a+1) → IsLocalRing.ResidueField T), SmallOnCentre M points →
    ∀ (ch : SquareForms T a d → H) (cl : Y →ₗ[ℚ] H),
    SheetTrace P x z (fun j => centre j - 1) points ch cl →
    ∀ pol β : H, pol ∈ LinearMap.range cl →
    (∃ u v : ℚ, u ≠ 0 ∧ β = u • ch M + v • pol) →
    h * threshold m b a d A e (width ℂ M e) < N →
    0 < q m (width ℂ M e) (D_e A a d e) ∧
    DominantPencil M P x z (fun j => centre j - 1) ∧ ∃ γ : Y, cl γ = β
  twist : ∀ {a d e : ℕ} {T Z : Type} [CommRing T] [Algebra ℂ T] [IsLocalRing T]
    [AddCommGroup Z] [Module T Z] [Module.Finite T Z], 1 ≤ e →
    ∀ (M : SquareForms T a d) (res : MvPolynomial (Fin (a+1)) T →ₗ[T] Z) (c : Fin (d+1) → ℚ),
    (Module.finrank (IsLocalRing.ResidueField T) (Fibre T Z) : ℚ) = ∑ i, c i * (e : ℚ)^i.val →
    Submodule.span (IsLocalRing.ResidueField T) (Set.range fun t : Sym (Fin (a+1)) e =>
      (1 : IsLocalRing.ResidueField T) ⊗ₜ[T] res (monomial (Sym.equivNatSum _ e t).val 1)) = ⊤ →
    ∃ M' : SquareForms T a d, (∀ i j, (M' i j).IsHomogeneous e) ∧
      (∀ i j, res (M' i j) = res (M i j)) ∧
      width ℂ M' e ≤ ((2*d)^2 * hilbertConstant c) * e^d
  eventual : ∀ m b a d A B : ℕ, 0 < d → ∀ e s N : ℕ → ℕ, Tendsto N atTop atTop →
    (∀ᶠ i in atTop, 1 ≤ e i) → (∀ᶠ i in atTop, s i ≤ B * e i ^ d) →
    (fun i => (e i : ℝ)) =o[atTop] (fun i => Real.log (N i) ^ (d : ℝ)⁻¹) →
    ∀ᶠ i in atTop, threshold m b a d A (e i) (s i) < N i
  twistTest : ∀ {m b a d A e₀ : ℕ} {H Y : Type} [CommRing H] [Algebra ℚ H]
    [AddCommGroup Y] [Module ℚ Y] (F : Family H Y m b a d A e₀) (β : H), β ∈ F.flat →
    ∀ N e : ℕ → ℕ, Tendsto N atTop atTop →
    (fun i => (e i : ℝ)) =o[atTop] (fun i => Real.log (N i) ^ (d : ℝ)⁻¹) →
    ∀ coeff : Fin (d+1) → ℚ,
    (∀ i, Nonempty (EntrySections (F.jet 1 (N i)) (e i) coeff) ∧
      ∃ u M, (F.jet 1 (N i)).Rep e₀ F.pol β u (e i) M) → β ∈ LinearMap.range F.cl
  polynomialArc : ∀ {m b a d A e₀ e N E S : ℕ} {H Y : Type} [CommRing H] [Algebra ℚ H]
    [AddCommGroup Y] [Module ℚ Y] (J : Jet H m a d) {pol β : H} {u : ℚ},
    0 < m → ∀ {M : SquareForms J.T a d}, J.Rep e₀ pol β u e M →
    ∀ (z : Fin b → Fin m → ℂ) (centre : Fin b → ℂ) (cl : Y →ₗ[ℚ] H),
    pol ∈ LinearMap.range cl → ∀ flat : Submodule ℚ H, β ∈ flat → pol ∈ flat →
    Incidence J A e₀ N z centre cl flat → e ≤ E → width ℂ M e ≤ S →
    (∀ j, (∑ i, algebraMap ℂ J.T (z j i) * J.x i) - algebraMap ℂ J.T (centre j) =
      J.π (PowerSeries.X ^ ((R m S d (D_e A a d E)+1)^j.val))) →
    radicalExponent m (width ℂ M e) d (D_e A a d e) *
      ((R m S d (D_e A a d E)+1)^b-1) < N → β ∈ LinearMap.range cl
  main : ∀ {m b a d A e₀ c : ℕ} {H Y X : Type} [CommRing H] [Algebra ℚ H]
    [AddCommGroup Y] [Module ℚ Y] [TopologicalSpace X] [BaireSpace X] [Nonempty X]
    (F : Family H Y m b a d A e₀) (G : CycleGeometry F c X),
    ∃ C : ℕ, 1 < C ∧ ∀ β ∈ F.flat,
      (β ∈ LinearMap.range F.cl ↔ ∀ x, β ∈ G.alg x) ∧
      (β ∈ LinearMap.range F.cl ↔ ∃ L : ℝ, ∀ N ≥ 1, F.B β N ≤ ENNReal.ofReal L) ∧
      (β ∈ LinearMap.range F.cl ↔ Sublog (F.B β)) ∧ Obstruction F C β

theorem paperJ_foundations_and_main : FoundationsAndMain where
  conversion g := SM_A1.lemma_conversion g
  equations P M Y := SM_A1.lemma_equations P M Y
  radical hm G hD E hE := ⟨SM_A2.q_pos hm hD, SM_A1.lemma_radical G hD E hE⟩
  jet hm P M he G φ hφ p hp hu :=
    ⟨SM_A2.q_pos hm (degree_growth _ _ _ _).1, SM_A1.incidence_jet P M he G φ hφ p hp hu⟩
  onestep M hm hh hom P he G pr x hb res hres hl z centre lam hlam π hπ hy points hs
      ch cl trace pol β hpol rep large :=
    SM_A2.prop_onestep M hm hh hom P he G pr x hb res hres hl z centre lam hlam π hπ hy
      points hs ch cl trace pol β hpol rep (by
        simpa only [threshold, radicalExponent, mul_assoc] using large)
  twist he M := SM_A2.cor_twist he M
  eventual := SM_A2.twist_eventually
  twistTest F := SM_G1.twist_test F
  polynomialArc J := by
    intro pol β u hm M rep z centre cl hp flat hβ hpol I he hs hy hN
    exact SM_G1.polynomial_arc J hm rep z centre cl hp flat hβ hpol I he hs hy hN
  main F G := SM_G1.theorem_main F G

/-! ## §5. Finite tests and the Prym eightfold -/

/-- Finiteness at each CM test holds independently of coverage. Coverage
is needed to infer algebraicity for all the classes from the sublog tests.
In the Prym conclusion a single positive k works at every order. -/
structure FiniteAndPrym : Prop where
  finite : ∀ {m b a d A e₀ c : ℕ} {H Y X : Type} [CommRing H] [Algebra ℚ H]
    [AddCommGroup Y] [Module ℚ Y] [TopologicalSpace X]
    (F : Family H Y m b a d A e₀) (G : CycleGeometry F c X) (x : X),
    AbelianGeometry F G x → ∀ {β : H}, β ∈ F.flat → β ∈ G.alg x →
      UniformScalar F β ∧ ∀ N ≥ 1, F.B β N < ⊤
  cm : ∀ {Class I : Type} {alg : Class → Prop} (T : I → CMTest Class alg),
    (∀ i, UniformScalar (T i).F (T i).β ∧ ∀ N ≥ 1, (T i).F.B (T i).β N < ⊤) ∧
    ((∀ z : Class, ∃ i y, (T i).value y = z) →
      ((∀ z, alg z) ↔ ∀ i, Sublog ((T i).F.B (T i).β)))
  prym : ∀ {m b a A e₀ : ℕ} {H Y : Type} [CommRing H] [Algebra ℚ H]
    [AddCommGroup Y] [Module ℚ Y] (F : Family H Y m b a 8 A e₀)
    (D : ∀ N, Charts (F.jet 1 N).T H a 8) (read : H →ₗ[ℚ] PrymSpace) (β : H),
    read β = betaP → (∀ N ≥ 1, ∃ t : ℚ, read ((D N).g.pol^4) = t • thetaFour) →
    VirtualLifts F D 4 β →
    ∃ k : ℤ, 0 < k ∧ ∀ N ≥ 1, ∃ (V : (D N).B)
      (M : Matrix (Fin 16) (Fin 16) (MvPolynomial (Fin (a+1)) (F.jet 1 N).T)) (e : ℕ),
      e₀ ≤ e ∧ ImageBundle (D N).g V e M ∧ (D N).g.rank V = 8 ∧
      prymPair betaP (read ((D N).g.ch 4 ((D N).g.cls V))) = 18*k ∧
      primitiveSquare (read ((D N).g.ch 4 ((D N).g.cls V))) = 18*(k : ℚ)^2
  gram : ∀ k t : ℚ, prymGram.det = 1377810 ∧ prymGram.rank = 3 ∧
    prymGram *ᵥ prymA = (1890 : ℚ) • prymA ∧
    prymPair thetaFour thetaFour = 3265920 ∧
    prymPair betaP thetaFour = 0 ∧ prymPair betaP betaP = 18 ∧
    prymPair betaP (k • betaP + t • thetaFour) = 18*k ∧
    primitiveSquare (k • betaP + t • thetaFour) = 18*k^2

theorem paperJ_finite_and_prym : FiniteAndPrym where
  finite F G x := SM_G1.theorem_finite F G x
  cm T := ⟨fun i => SM_G1.finite_cm (T i), SM_G1.finite_criterion T⟩
  prym F D := SM_G1.prym_all_orders F D
  gram := SM_A2.prym_calculation

/-! ## §6. Common specialization and the rank criterion -/

/-- The common bound on base degree and height governs both the graph
degree and the column estimates. Sampling surjectivity concerns only the
fixed principal open, independently of the catalogue. -/
structure ArithAndRankTest : Prop where
  arith : ∀ {a d r : ℕ} (S : Sampling a d r) (e₀ m baseDeg baseHeight t : ℕ),
    ∃ C : ℝ, 0 < C ∧ ∀ (B : ℝ) (hB : 2 ≤ B) (L : Catalogue a d e₀ B),
      (Fintype.card (Fin t → Fin L.n) : ℝ) ≤ Real.exp (t*B) ∧
      (ArithmeticGeometry S L hB m (max baseDeg baseHeight) t → Specializes S L t C)
  ranktest : ∀ {a d r e₀ : ℕ} {V : Type} [AddCommGroup V] [Module ℚ V]
    [FiniteDimensional ℚ V] (S : Sampling a d r) (D : Duality S.generic V),
    Conversion S e₀ S.c.val D.lo → Conversion S e₀ (d - S.c.val) D.hi →
    (∀ t (z : Fin t → ComplexMember S e₀), Nonempty (Spread z)) →
    ∀ {B : ℝ → ℝ} (L : ∀ P, Catalogue a d e₀ (B P)), Exhaustive L →
    ∀ m baseDeg baseHeight : ℕ, Tendsto B atTop atTop → B =o[atTop] Real.log →
    (∀ P (hP : 2 ≤ B P), ArithmeticGeometry S (L P) hP m (max baseDeg baseHeight)
      ((S.generic.rInf + 1) + (S.generic.rInf + 1))) →
    (∀ p : ℕ, p.Prime → ∀ u, ¬p ∣ S.M₀ → ¬AS_A3.vanishes S.openEq p u → Nonempty (S.above p u)) →
    RareFailure S L ∧ (AS_A3.RHC S.generic D.lo ↔
      ∃ ε : ℝ, 0 < ε ∧ ∃ᶠ P : ℝ in atTop, 0 < (sampleSpace S (L P)).sampleCount P ∧
        P^((-1 : ℝ)+ε) ≤ AS_G2.witnessFraction (sampleSpace S (L P)) (Module.finrank ℚ V) 0 P)

theorem paperJ_arith_and_ranktest : ArithAndRankTest where
  arith S e₀ m baseDeg baseHeight t := SM_G1.theorem_arith S e₀ m (max baseDeg baseHeight) t
  ranktest S D low high geo := by
    intro B L exh m baseDeg baseHeight diverges growth arith onto
    have hSurj : AS_G2.SurjectiveSamples (sampleSpace S (L 0)) := by
      intro p hp u hu
      let : Fact p.Prime := ⟨hp⟩
      rw [AS_A3.Presentation.samples, dite_eq_left hp] at hu
      obtain ⟨_, hM, hU⟩ := Finset.mem_filter.mp hu
      exact onto p hp u hM hU
    exact SM_G1.cor_ranktest S D low high geo L exh m (max baseDeg baseHeight)
      diverges growth arith (surj := fun _ => hSurj)

/-! ## §7. The two logarithmic scales on elliptic powers -/

section Supports

variable {a d e₀ : ℕ} {K Q : Type} [Field K] [AddCommGroup Q] [Module K Q]
  {H : ℕ → Type} [∀ p, CommRing (H p)] [∀ p, Algebra K (H p)]
  (S : Sampling a d 0) (E : ∀ p, Reduction K (S.k p) (H p) a d)
  (sp : ∀ p, Q →ₗ[K] H p) (good : ℕ → Prop)

/-- Packing is required only up to matrix cost B. Comparison refers to
the actual listed form, including its degree and its coefficient field. -/
structure SupportComparison (B : ℝ) {budget : ℝ} (L : Catalogue a d e₀ budget) : Prop where
  pack : ∀ p, good p → ∀ e M, Admissible (E p) e M → matrixCost M e ≤ B →
    ∃ u ∈ (sampleSpace S L).samples p, ∃ y, ∃ z : Listed L (S.points p u y), z.form = ⟨e,M⟩
  compare : ∀ p, good p → ∀ u y (z : Listed L (S.points p u y)),
    JointLift (fun _ : Fin 1 => z) →
      (E p).character z.form.e z.form.M ∈ LinearMap.range (sp p)

/-- In dimension zero there are no exceptional sample components. The
one prime set for the enlarged catalogue costs exp((C * κ) * B). -/
theorem scaled_cover {C κ B : ℝ} (hC : 0 < C) (hκ : 1 ≤ κ) (hB : 2 ≤ B)
    (L : Catalogue a d e₀ (κ * B)) (spec : Specializes S L 1 C)
    (ok : ∀ p, good p → Nat.Prime p ∧ ¬p ∣ S.M₀)
    (cmp : SupportComparison S E sp good B L) :
    ArithmeticCover E sp good (C * κ) B := by
  obtain ⟨bad, _, mass, lift⟩ := spec
  refine ⟨1, fun _ => bad, ?_, fun _ => ?_, ?_⟩
  · simpa using Real.one_le_exp (mul_nonneg (mul_nonneg hC.le (zero_le_one.trans hκ))
      (zero_le_two.trans hB))
  · rwa [mul_assoc]
  intro p hp e M had hm
  refine ⟨0, fun safe => ?_⟩
  let : Fact p.Prime := ⟨(ok p hp).1⟩
  obtain ⟨_, _, _, _, _, empty, joint⟩ := lift p safe (ok p hp).2
  obtain ⟨u, hu, y, z, hz⟩ := cmp.pack p hp e M had hm
  have old := cmp.compare p hp u y z (joint u hu (by simp [empty rfl]) y (fun _ => z))
  rw [hz] at old
  exact old

end Supports

/-- The upper equality descends to the original field. On the low side
C is fixed before the enlargement factor, the catalogues and the dyadic
interval. The two covers exhibit the loss at each change of budget. -/
structure EllipticScale : Prop where
  upper : ∀ {a d c p s D : ℕ} {k K L V H : Type} [Field k] [Field K] [Algebra k K]
    [CommRing V] [Algebra k V] [CommRing H] [Algebra k H] [Algebra K H]
    [IsScalarTower k K H] [Field L] [CharZero K]
    (E₀ : Reduction k L V a d) (E : Reduction K L H a d),
    OrdinaryModel E c p s D → D + 2 ≤ p →
    ∀ i : V →ₗ[k] H, Function.Bijective (i.liftBaseChange K) →
    (∀ x, x ∈ E₀.part ↔ i x ∈ E.part) → (∀ x, i (E₀.F x) = E.F (i x)) →
    E₀.points = E.points → E₀.cutoff = E.cutoff →
    (∀ e M, i (E₀.character e M) = E.character e M) →
    0 < upperConstant ((2*d)^2*s) ∧
    W E₀ (upperConstant ((2*d)^2*s) * Real.log p) = Tate E₀ ∧
    boundedSpan E₀ p ((2*d)^2*s) D = Tate E₀
  low : ∀ {a d : ℕ} (S : Sampling a d 0) (e₀ m baseDeg baseHeight : ℕ),
    ∃ C : ℝ, 0 < C ∧ ∀ (κ : ℝ) (hκ : 1 ≤ κ)
      {K Q : Type} [Field K] [AddCommGroup Q] [Module K Q]
      {H : ℕ → Type} [∀ p, CommRing (H p)] [∀ p, Algebra K (H p)]
      (E : ∀ p, Reduction K (S.k p) (H p) a d) (sp : ∀ p, Q →ₗ[K] H p) (good : ℕ → Prop),
      0 < d → (∀ p, good p → (E p).points.Nonempty) →
      (∀ p, good p → Nat.Prime p ∧ ¬p ∣ S.M₀) →
      (∀ (B : ℝ) (hB : 2 ≤ B), ∃ L : Catalogue a d e₀ (κ * B),
        ArithmeticGeometry S L (hB.trans (le_mul_of_one_le_left (zero_le_two.trans hB) hκ))
          m (max baseDeg baseHeight) 1 ∧ SupportComparison S E sp good B L) →
      (∀ B ≥ 2, ArithmeticCover E sp good (C * κ) B) ∧
      (∀ B ≥ 0, ArithmeticCover E sp good (4 * C * κ) B) ∧
      ∀ B₀ : ℝ, (∀ p, good p → LinearMap.range (sp p) ≤ W (E p) B₀) →
        ∀ P : ℕ, 2 ≤ P → B₀ ≤ 1/(8*(4*C*κ)) * Real.log P →
          ∃ t : Finset ℕ, (t.card : ℝ) ≤ Real.sqrt P / Real.log P ∧
            ∀ p, P ≤ p → p ≤ 2*P → good p → p ∉ t →
              W (E p) (1/(8*(4*C*κ)) * Real.log p) = LinearMap.range (sp p)

theorem paperJ_elliptic_scale : EllipticScale where
  upper := SM_A2.theorem_ell
  low S e₀ m baseDeg baseHeight := by
    obtain ⟨C, hC, specialize⟩ := SM_G1.theorem_arith S e₀ m (max baseDeg baseHeight) 1
    refine ⟨C, hC, ?_⟩
    intro κ hκ K Q _ _ _ H _ _ E sp good hd points ok catalogues
    have hκ' : 0 < κ := zero_lt_one.trans_le hκ
    have cover : ∀ B ≥ 2, ArithmeticCover E sp good (C * κ) B := by
      intro B hB
      obtain ⟨L, geo, cmp⟩ := catalogues B hB
      have large : 2 ≤ κ * B := hB.trans (le_mul_of_one_le_left (zero_le_two.trans hB) hκ)
      exact scaled_cover S E sp good hC hκ hB L ((specialize _ large L).2 geo) ok cmp
    have all := SM_G1.all_budgets E sp good hd points (mul_pos hC hκ') cover
    rw [← mul_assoc] at all
    refine ⟨cover, all, ?_⟩
    intro B₀ spread P hP hB
    exact SM_A2.theorem_ell_low E sp good (by positivity : 0 < 4*C*κ) all spread hP hB

/-- Paper J. Each conjunct can be used with its own geometric hypotheses. -/
theorem paperJ_main :
    FoundationsAndMain ∧ FiniteAndPrym ∧ ArithAndRankTest ∧ EllipticScale :=
  ⟨paperJ_foundations_and_main, paperJ_finite_and_prym,
    paperJ_arith_and_ranktest, paperJ_elliptic_scale⟩

end Proofs.SparseCycleMatrices.SM_ASM
end
