import CannasHarness.CodexAIGCChapter30CompactLiouvillePolynomial
import Mathlib.Topology.Order.IntermediateValue

/-! §30.3, fixed-base local strip. Propagate the sign of the actual signed
chart coefficient from a single parameter. Neither the absolute density
nor the resulting polynomial is used as an orientation hypothesis. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Function Module MeasureTheory TopologicalSpace
open scoped Manifold ContDiff Topology ENNReal BigOperators

namespace CannasHarness.Smooth.Ch30LocalDHDensity
open Ch30CouplingNearZero Ch17HodgeCovector Ch17HodgeOverlap Ch17IntegratedAdjoint
  Ch17TopFormLinearity Ch17TopFormChartIntegral Ch30ReducedVolume

private theorem stripSignPositive {S : Set ℝ} (hS : IsPreconnected S)
    {f : ℝ → ℝ} (hf : ContinuousOn f S) (hN : ∀ s ∈ S, f s ≠ 0)
    {t₀ : ℝ} (ht₀ : t₀ ∈ S) (h₀ : 0 < f t₀) :
    ∀ t ∈ S, 0 < f t := by
  intro t ht
  by_contra hn
  have htneg : f t ≤ 0 := le_of_not_gt hn
  have hz : (0 : ℝ) ∈ f '' S :=
    hS.intermediate_value ht ht₀ hf ⟨htneg, h₀.le⟩
  obtain ⟨s, hs, he⟩ := hz
  exact hN s hs he

private def orientationFrame (m : ℕ) : Basis (Fin (2*m)) ℝ (ReducedModel m) :=
  (EuclideanSpace.basisFun _ _).toBasis

section FixedBase
variable {m : ℕ} {X Z B G : Type*}
  [TopologicalSpace X] [ChartedSpace (AmbientModel m) X] [IsManifold 𝓘(ℝ,AmbientModel m) ∞ X]
  [TopologicalSpace Z] [ChartedSpace (LevelModel m) Z] [IsManifold 𝓘(ℝ,LevelModel m) ∞ Z]
  [TopologicalSpace B] [ChartedSpace (ReducedModel m) B] [IsManifold 𝓘(ℝ,ReducedModel m) ∞ B]
  [CommGroup G] [TopologicalSpace G] [ChartedSpace ℝ G]
  {ψ : SmoothAction ℝ G (AmbientModel m) X}
  {w : SymplecticForm (AmbientModel m) X} {moment : X → ℝ}
local notation "FB" => ReducedModel m
local notation "IB" => 𝓘(ℝ,FB)
local notation "b" => orientationFrame m

/-- The inverse chart derivative transports the actual affine tensor's
vanishing radical to the Euclidean chart, on its actual target. -/
private theorem orientationChart_leftNondegenerate
    (A : Form FB B 2) (hA : A.IsNondegenerate) (y : B) (x : FB)
    (hx : x ∈ (chartAt FB y).target) :
    ∀ u : FB, (∀ v : FB, Form.inChart A y x ![u,v] = 0) → u = 0 := by
  let e := (chartAt FB y).symm
  let L := ((mdifferentiable_chart (I := IB) y).symm.mfderiv hx)
  intro u hu
  apply L.injective
  rw [_root_.map_zero]
  apply hA (e x) (L u)
  intro q
  obtain ⟨v, rfl⟩ := L.surjective q
  have he : (L : FB → FB) ∘ ![u,v] = ![L u,L v] := by
    funext i
    fin_cases i <;> rfl
  have hv := hu v
  change A (e x) ((L : FB → FB) ∘ ![u,v]) = 0 at hv
  rw [he] at hv
  exact hv

/-- The actual skew matrix is invertible by the left-radical criterion. -/
private theorem orientationSkewDet_ne_zero
    (A : AlternatingFiber FB 2)
    (hA : ∀ u : FB, (∀ v : FB, A ![u,v] = 0) → u = 0) :
    (nativeDensitySkew b A).det ≠ 0 := by
  let l : (FB →L[ℝ] ℝ) →ₗ[ℝ] FB →ₗ[ℝ] ℝ := ContinuousLinearMap.coeLM ℝ
  let C := ContinuousAlternatingMap.ofSubsingletonLIE (𝕜 := ℝ)
    (E := FB) (F := ℝ) (0 : Fin 1)
  let Q : LinearMap.BilinForm ℝ FB := l.comp (C.symm.toLinearEquiv.toLinearMap.comp A.curryLeft.toLinearMap)
  have hEval (u v : FB) : Q u v = A ![u,v] := by
    have h := congrArg (fun a : AlternatingFiber FB 1 => a ![v]) (C.apply_symm_apply (A.curryLeft u))
    change Q u v = A.curryLeft u ![v] at h
    exact h
  have hQ : Q.Nondegenerate := by
    refine LinearMap.BilinForm.Nondegenerate.ofSeparatingLeft ?_
    intro u hu
    apply hA u
    intro v
    rw [← hEval]
    exact hu v
  have hK : LinearMap.BilinForm.toMatrix b Q = nativeDensitySkew b A := by
    ext i j
    change LinearMap.BilinForm.toMatrix b Q i j = A ![b i,b j]
    rw [LinearMap.BilinForm.toMatrix_apply, hEval]
  rw [← hK]
  exact (LinearMap.BilinForm.nondegenerate_iff_det_ne_zero b).1 hQ

omit [IsManifold 𝓘(ℝ,FB) ∞ B] in
private theorem orientationPower_eval
    (A : SmoothForms (E := FB) (M := B) 2) (y : B) (k : ℕ) :
    fiberWedgePower b (A.1 y) k = (smoothTwoFormPower b A k).1 y := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [fiberWedgePower,smoothTwoFormPower,ih]
    rfl

omit [IsManifold 𝓘(ℝ,FB) ∞ B] in
private theorem orientationPower_inChart
    (A : SmoothForms (E := FB) (M := B) 2) (y : B) (x : FB) :
    fiberWedgePower b (Form.inChart A.1 y x) m =
      Form.inChart (smoothTwoFormPower b A m).1 y x := by
  unfold Form.inChart Form.pullback
  rw [cylinder_fiberWedgePower_pullback b b, orientationPower_eval]

/-- Use the signed finite affine wedge expansion, before the absolute
value and conversion to a nonnegative measure used in the owner density. -/
private theorem orientationAffineCoeff_continuous
    (R : Reduction (Z := Z) (B := B) (ψ := ψ) (w := w) (moment := moment) 0)
    (β : SmoothForms (E := FB) (M := B) 2) (y : B) (x : FB) :
    Continuous (fun t : ℝ => topFormCoefficient b (affineBaseTopForm R β t) y x) := by
  let om : SmoothForms (E := FB) (M := B) 2 := ⟨R.reduced.form,R.reduced.isSymplectic.1⟩
  let ev : SmoothForms (E := FB) (M := B) (2*m) →ₗ[ℝ] ℝ :=
    { toFun := fun (A : SmoothForms (E := FB) (M := B) (2*m)) =>
        topFormCoefficient b A.1 y x
      map_add' := by intro A H; rfl
      map_smul' := by intro a A; rfl }
  obtain ⟨a, ha⟩ := smoothTwoFormPower_affine_coefficients b om β m
  have hform : (fun t : ℝ => topFormCoefficient b (affineBaseTopForm R β t) y x) =
      fun t : ℝ => ∑ i ∈ Finset.range (m+1), t^i * ev (a i) := by
    funext t
    change ev (smoothTwoFormPower b (om - t • β) m) = _
    rw [ha t, map_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [map_smul, smul_eq_mul]
  rw [hform]
  exact continuous_finsetSum _ (fun i _ => (continuous_id.pow i).mul continuous_const)

set_option maxHeartbeats 950000 in
/-- On the fixed support strip, one positive parameter determines the
actual affine chart coefficient's sign. Nonvanishing is derived from
nondegeneracy of the actual form, not assumed for the coefficient. -/
theorem affineTopFormCoefficient_positive_of_base_positive
    (R : Reduction (Z := Z) (B := B) (ψ := ψ) (w := w) (moment := moment) 0)
    (β : SmoothForms (E := FB) (M := B) 2) (ε t₀ : ℝ) (ht₀ : |t₀| < ε)
    (hN : ∀ t : ℝ, |t| < ε → (R.reduced.form - t • β.1).IsNondegenerate)
    (h₀ : ∀ y x, x ∈ (chartAt FB y).target →
      0 < topFormCoefficient b (affineBaseTopForm R β t₀) y x) :
    ∀ t : ℝ, |t| < ε → ∀ y x, x ∈ (chartAt FB y).target →
      0 < topFormCoefficient b (affineBaseTopForm R β t) y x := by
  intro t ht y x hx
  let S : Set ℝ := {s : ℝ | |s| < ε}
  have hS : IsPreconnected S := by
    have he : S = Ioo (-ε) ε := by
      ext s
      change |s| < ε ↔ -ε < s ∧ s < ε
      exact abs_lt
    rw [he]
    exact isPreconnected_Ioo
  let om : SmoothForms (E := FB) (M := B) 2 := ⟨R.reduced.form,R.reduced.isSymplectic.1⟩
  let σ (s : ℝ) : SmoothForms (E := FB) (M := B) 2 := om - s • β
  let A (s : ℝ) := Form.inChart (σ s).1 y x
  let f (s : ℝ) := topFormCoefficient b (affineBaseTopForm R β s) y x
  let D (s : ℝ) := (nativeDensitySkew b (A s)).det
  let k : ℝ := (m.factorial : ℝ)⁻¹
  have hk : 0 < k := inv_pos.mpr (by exact_mod_cast Nat.factorial_pos m)
  have hA : Continuous A := by
    have he : A = fun s : ℝ => Form.inChart R.reduced.form y x - s • Form.inChart β.1 y x := by
      funext s
      ext v
      rfl
    rw [he]
    exact continuous_const.sub (continuous_id.smul continuous_const)
  have hD : Continuous D := by
    have hc : Continuous (fun s : ℝ => nativeDensitySkew b (A s)) := by
      refine continuous_matrix (fun i j => ?_)
      exact (ContinuousAlternatingMap.apply ℝ FB ℝ ![b i,b j]).continuous.comp hA
    exact hc.matrix_det
  have hAn (s : ℝ) (hs : s ∈ S) :
      ∀ u : FB, (∀ v : FB, A s ![u,v] = 0) → u = 0 :=
    orientationChart_leftNondegenerate (σ s).1 (hN s hs) y x hx
  have hDn (s : ℝ) (hs : s ∈ S) : D s ≠ 0 :=
    orientationSkewDet_ne_zero (A s) (hAn s hs)
  have hdensity (s : ℝ) (hs : s ∈ S) : Real.sqrt (D s) = |k * f s| := by
    calc
      Real.sqrt (D s) = |nativeSignedTopCoefficient b (A s)| :=
        nativeDensity_matches_nondegenerate b (A s) (hAn s hs)
      _ = |k * f s| :=
        congrArg (fun T : AlternatingFiber FB (2*m) => |k * T b|)
          (orientationPower_inChart (σ s) y x)
  have hD₀ : 0 < D t₀ := by
    apply Real.sqrt_pos.mp
    rw [hdensity t₀ ht₀, abs_of_pos (mul_pos hk (h₀ y x hx))]
    exact mul_pos hk (h₀ y x hx)
  have hDpos := stripSignPositive hS hD.continuousOn hDn ht₀ hD₀
  have hfn (s : ℝ) (hs : s ∈ S) : f s ≠ 0 := by
    intro hz
    have h := hdensity s hs
    rw [hz, mul_zero, abs_zero] at h
    exact (ne_of_gt (Real.sqrt_pos.mpr (hDpos s hs))) h
  exact stripSignPositive hS (orientationAffineCoeff_continuous R β y x).continuousOn
    hfn ht₀ (h₀ y x hx) t ht

variable [T2Space B] [CompactSpace B] [MeasurableSpace B] [BorelSpace B]

/-- V420's finite native affine mass polynomial, with positivity assumed
only at one parameter and actual affine nondegeneracy on the strip. -/
theorem affineReducedLiouvilleMass_polynomial_of_base_positive
    (R : Reduction (Z := Z) (B := B) (ψ := ψ) (w := w) (moment := moment) 0)
    (β : SmoothForms (E := FB) (M := B) 2) (ε t₀ : ℝ) (ht₀ : |t₀| < ε)
    (ho : PositiveAtlas b B)
    (hN : ∀ t : ℝ, |t| < ε → (R.reduced.form - t • β.1).IsNondegenerate)
    (h₀ : ∀ y x, x ∈ (chartAt FB y).target →
      0 < topFormCoefficient b (affineBaseTopForm R β t₀) y x) :
    ∃ P : Polynomial ℝ, P.natDegree ≤ m ∧ ∀ t : ℝ, |t| < ε →
      ∀ (W : SymplecticForm FB B), W.form = R.reduced.form - t • β.1 →
      ∀ η : LiouvilleMeasure (n := m) W,
        η.measure univ = ENNReal.ofReal (P.eval t) ∧ η.measure univ < (∞ : ℝ≥0∞) := by
  exact affineReducedLiouvilleMass_polynomial R β ε ho
    (fun t ht y x hx => (affineTopFormCoefficient_positive_of_base_positive
      R β ε t₀ ht₀ hN h₀ t ht y x hx).le)

end FixedBase

section Model
variable {m : ℕ} {X Z B G : Type*}
  [TopologicalSpace X] [ChartedSpace (AmbientModel m) X] [IsManifold 𝓘(ℝ,AmbientModel m) ∞ X]
  [TopologicalSpace Z] [ChartedSpace (LevelModel m) Z] [IsManifold 𝓘(ℝ,LevelModel m) ∞ Z]
  [TopologicalSpace B] [ChartedSpace (ReducedModel m) B] [IsManifold 𝓘(ℝ,ReducedModel m) ∞ B]
  [T2Space B] [CompactSpace B] [Nonempty B]
  [CommGroup G] [TopologicalSpace G] [ChartedSpace ℝ G] [LieGroup 𝓘(ℝ,ℝ) ∞ G]
  {ψ : SmoothAction ℝ G (AmbientModel m) X}
  {w : SymplecticForm (AmbientModel m) X} {moment : X → ℝ}
local notation "EL" => LevelModel m
local notation "FB" => ReducedModel m
local notation "V" => RealCoordinates (2*(m+1))
local notation "IL" => 𝓘(ℝ,EL)
local notation "IR" => 𝓘(ℝ,ℝ)
local notation "IT" => 𝓘(ℝ,EL × ℝ)
local instance (priority := 10) orientationCylinderCharts : ChartedSpace (EL × ℝ) (Z × ℝ) :=
  prodChartedSpace EL Z ℝ ℝ
local instance orientationCylinderManifold : IsManifold IT ∞ (Z × ℝ) := by
  have h : IsManifold (ModelWithCorners.prod IL IR) ∞ (Z × ℝ) := inferInstance
  rw [modelWithCornersSelf_prod]
  exact h

set_option maxHeartbeats 2000000 in
/-- Actual V420 model polynomial with the sign fixed at only one
parameter. V419 supplies the actual affine slice witness at each time. -/
theorem actualModelCylinder_density_polynomial_of_base_positive
    (R : Reduction (Z := Z) (B := B) (ψ := ψ) (w := w) (moment := moment) 0)
    (α : Form EL Z 1) (hα : IsNormalizedCircleConnection R.action α)
    (β : SmoothForms (E := FB) (M := B) 2)
    (hβ : Form.pullback (E := EL) R.quotient β.1 = Form.exteriorDerivative α)
    (p : PeriodOneCircleCoordinates G) (ε : ℝ) (hε : 0 < ε)
    (t₀ : ℝ) (ht₀ : |t₀| < ε) (ho : PositiveAtlas (orientationFrame m) B)
    (h₀ : ∀ y x, x ∈ (chartAt FB y).target →
      0 < topFormCoefficient (orientationFrame m) (affineBaseTopForm R β t₀) y x) :
    let U := momentOpenStrip Z ε
    let L : (EL × ℝ) ≃L[ℝ] V := (euclideanLastLinearSplit (2*m+1)).symm
    letI := linearRechart (M := U) L
    letI := linearRechart_isManifold (M := U) L
    letI : MeasurableSpace B := borel B
    letI : BorelSpace B := ⟨rfl⟩
    ∀ [MeasurableSpace U] [BorelSpace U] [SecondCountableTopology U] (W : SymplecticForm V U)
      (_hW : ∀ z : U, (show AlternatingFiber V 2 from W.form z) =
        (show AlternatingFiber (EL × ℝ) 2 from couplingForm R.quotient R.reduced α z.val).compContinuousLinearMap L.symm.toContinuousLinearMap)
      (η : LiouvilleMeasure (n := m+1) W),
      ∃ P : Polynomial ℝ, P.natDegree ≤ m ∧
        ∃ C : ℕ → PrincipalCylinderOwner R.action R.quotient,
          (⋃ i, (C i).basePatch) = univ ∧
          let ρ : ℝ → ℝ≥0∞ := fun t => ∑' i,
            ∫⁻ x in (chartAt FB (C i).center) '' (disjointed (fun k => (C k).basePatch) i),
              extendedModelReducedOwnerCoefficient R β (C i).center (x,t) ∂volume
          Measurable ρ ∧
          Measure.map (cylinderTime (Z := Z) ε) η.measure =
            ((volume : Measure ℝ).restrict {t : ℝ | |t| < ε}).withDensity ρ ∧
          ∀ t : ℝ, |t| < ε → ρ t = ENNReal.ofReal (P.eval t) ∧ ρ t < (∞ : ℝ≥0∞) := by
  dsimp only
  let U := momentOpenStrip Z ε
  let L : (EL × ℝ) ≃L[ℝ] V := (euclideanLastLinearSplit (2*m+1)).symm
  letI := linearRechart (M := U) L
  letI := linearRechart_isManifold (M := U) L
  letI : MeasurableSpace B := borel B
  letI : BorelSpace B := ⟨rfl⟩
  intro mU bU scU W hW η
  obtain ⟨_, _, _, _, hSlice⟩ :=
    actualModelCylinder_density_eq_reducedLiouvilleMass R α hα β hβ p ε hε W hW η
  have hN (t : ℝ) (ht : |t| < ε) : (R.reduced.form - t • β.1).IsNondegenerate := by
    obtain ⟨Wt, hform, _, _⟩ := hSlice t ht
    rw [← hform]
    exact Wt.isSymplectic.2.2
  have hpos := affineTopFormCoefficient_positive_of_base_positive R β ε t₀ ht₀ hN h₀
  exact actualModelCylinder_density_polynomial R α hα β hβ p ε hε ho
    (fun t ht y x hx => (hpos t ht y x hx).le) W hW η

end Model

#print axioms affineTopFormCoefficient_positive_of_base_positive
#print axioms affineReducedLiouvilleMass_polynomial_of_base_positive
#print axioms actualModelCylinder_density_polynomial_of_base_positive
end CannasHarness.Smooth.Ch30LocalDHDensity
