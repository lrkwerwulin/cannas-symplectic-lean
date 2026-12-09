import CannasHarness.CodexAIGCChapter30LiouvilleChartGluing

/-! Cannas da Silva §30.3, PDF203/printed195, b015–017.
A true Euclidean angular product measure with the angular direction outermost. -/
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Function Module MeasureTheory
open scoped Manifold ContDiff Topology ENNReal
namespace CannasHarness.Smooth.Ch30LocalDHDensity
open Ch17HodgeCovector Ch30CouplingNearZero

section Reorder
variable {A : Type*} [MeasureSpace A]

/-- Reorder only the two physical scalar factors. The signed coefficient
continues to use base, angle, time; this map is only for Tonelli. -/
def angleLastReorder : ((A × ℝ) × ℝ) ≃ᵐ ((A × ℝ) × ℝ) :=
  MeasurableEquiv.prodAssoc.trans
    ((MeasurableEquiv.refl A).prodCongr
      (MeasurableEquiv.prodComm : (ℝ × ℝ) ≃ᵐ (ℝ × ℝ))) |>.trans
    MeasurableEquiv.prodAssoc.symm

theorem angleLastReorder_apply (z : (A × ℝ) × ℝ) :
    angleLastReorder z = ((z.1.1,z.2),z.1.2) := rfl

theorem angleLastReorder_preserves_volume [SFinite (volume : Measure A)] :
    MeasurePreserving (angleLastReorder (A := A)) := by
  let C := (MeasurableEquiv.refl A).prodCongr
      (MeasurableEquiv.prodComm : (ℝ × ℝ) ≃ᵐ (ℝ × ℝ))
  have hC : MeasurePreserving C := by
    refine ⟨C.measurable,?_⟩
    change Measure.map (Prod.map id Prod.swap)
      ((volume : Measure A).prod ((volume : Measure ℝ).prod volume)) =
      ((volume : Measure A).prod ((volume : Measure ℝ).prod volume))
    rw [← Measure.map_prod_map _ _ measurable_id measurable_swap,Measure.map_id,
      (Measure.measurePreserving_swap (μ := (volume : Measure ℝ))
        (ν := (volume : Measure ℝ))).map_eq]
  exact (volume_preserving_prodAssoc (α₁ := A) (β₁ := ℝ) (γ₁ := ℝ)).trans hC |>.trans
    (volume_preserving_prodAssoc (α₁ := A) (β₁ := ℝ) (γ₁ := ℝ)).symm

def principalAngleLastSplit (m : ℕ) :
    RealCoordinates (2*(m+1)) ≃ᵐ ((ReducedModel m × ℝ) × ℝ) :=
  (principalEuclideanSplit m).trans angleLastReorder

theorem principalAngleLastSplit_preserves_volume (m : ℕ) :
    MeasurePreserving (principalAngleLastSplit m) :=
  (principalEuclideanSplit_preserves_volume m).trans angleLastReorder_preserves_volume

end Reorder

section Window
variable {m : ℕ} {M : Type*}
  [TopologicalSpace M] [MeasurableSpace M]
  [ChartedSpace (RealCoordinates (2*(m+1))) M]
  [IsManifold 𝓘(ℝ,RealCoordinates (2*(m+1))) ∞ M]
local notation "V" => RealCoordinates (2*(m+1))
local notation "IV" => 𝓘(ℝ,V)
private def frameWindow (m : ℕ) := (EuclideanSpace.basisFun (Fin (2*(m+1))) ℝ).toBasis

/-- Actual Liouville mass on a Euclidean auxiliary principal-coordinate window,
with explicitly measurable base/time window. The coefficient is evaluated in
the signed order base, angle, time, while Tonelli integrates angle last. -/
theorem liouvilleMeasure_principalAngleWindow
    (W : SymplecticForm V M) (η : LiouvilleMeasure (n := m+1) W) (p : M)
    (e : OpenPartialHomeomorph V M)
    (he : ContMDiffOn IV IV ∞ e e.source) (he' : ContMDiffOn IV IV ∞ e.symm e.target)
    (A : Set (ReducedModel m × ℝ)) (hA : MeasurableSet A)
    (J : Set ℝ) (hJ : MeasurableSet J)
    (hwin : (principalAngleLastSplit m) ⁻¹' (A ×ˢ J) ⊆ e.source ∩ e ⁻¹' (chartAt V p).source)
    (f : ReducedModel m × ℝ → ℝ≥0∞) (hf : Measurable f)
    (hcoeff : ∀ y ∈ (principalAngleLastSplit m) ⁻¹' (A ×ˢ J), ENNReal.ofReal
      |nativeSignedTopCoefficient (frameWindow m) (Form.pullback e W.form y)| =
        f ((principalAngleLastSplit m) y).1) :
    η.measure (e '' ((principalAngleLastSplit m) ⁻¹' (A ×ˢ J))) =
      (∫⁻ b in A, f b ∂volume) * volume J :=
  liouvilleMeasure_productWindow W η p e he he' volume _ (principalAngleLastSplit_preserves_volume m)
    A hA J hJ hwin f hf hcoeff

/-- A literal coordinate slice in a genuine smooth chart through the cut
is null for the actual carrier, without angular factorization premises. -/
theorem liouvilleMeasure_principalAngularCut
    (W : SymplecticForm V M) (η : LiouvilleMeasure (n := m+1) W) (p : M)
    (e : OpenPartialHomeomorph V M)
    (he : ContMDiffOn IV IV ∞ e e.source) (he' : ContMDiffOn IV IV ∞ e.symm e.target)
    (A : Set (ReducedModel m × ℝ)) (hA : MeasurableSet A)
    (t : ℝ)
    (hcut : (principalAngleLastSplit m) ⁻¹' (A ×ˢ {t}) ⊆ e.source ∩ e ⁻¹' (chartAt V p).source) :
    η.measure (e '' ((principalAngleLastSplit m) ⁻¹' (A ×ˢ {t}))) = 0 :=
  liouvilleMeasure_angularCut_zero W η p e he he' volume _ (principalAngleLastSplit_preserves_volume m)
    A hA t hcut

end Window
open Ch17IntegratedAdjoint Ch17WedgeCombinatorics Ch17CoordinateWedge
  Ch30ReducedVolume Ch17TopFormLinearity
section TrueCoefficient
variable {m : ℕ} {X Z B G : Type*}
  [TopologicalSpace X] [ChartedSpace (AmbientModel m) X]
  [IsManifold 𝓘(ℝ, AmbientModel m) ∞ X]
  [TopologicalSpace Z] [ChartedSpace (LevelModel m) Z]
  [IsManifold 𝓘(ℝ, LevelModel m) ∞ Z]
  [TopologicalSpace B] [ChartedSpace (ReducedModel m) B]
  [IsManifold 𝓘(ℝ, ReducedModel m) ∞ B]
  [CommGroup G] [TopologicalSpace G] [ChartedSpace ℝ G]
  [LieGroup 𝓘(ℝ,ℝ) ∞ G]
  {ψ : SmoothAction ℝ G (AmbientModel m) X}
  {w : SymplecticForm (AmbientModel m) X} {moment : X → ℝ}
local notation "EL" => LevelModel m
local notation "FL" => ReducedModel m
local notation "IL" => 𝓘(ℝ,EL)
local notation "IB" => 𝓘(ℝ,FL)
local notation "IR" => 𝓘(ℝ,ℝ)
local notation "IP" => (ModelWithCorners.prod IB IR)
local notation "IT" => (ModelWithCorners.prod IL IR)
local notation "IQ" => (ModelWithCorners.prod IP IR)


set_option maxHeartbeats 600000 in
/-- Exact reduced coefficient whenever the Euclidean chart derivative
has been identified with the true principal period-time derivative.
There is no assumption of factorization of any measure. -/
theorem principalWindowCoefficient_of_exactDerivative
    (R : Reduction (Z := Z) (B := B) (ψ := ψ) (w := w) (moment := moment) 0)
    (α : Form EL Z 1) (hα : IsNormalizedCircleConnection R.action α)
    (β : SmoothForms (E := FL) (M := B) 2)
    (hβ : Form.pullback (E := EL) R.quotient β.1 = Form.exteriorDerivative α)
    {n : ℕ} (b : Module.Basis (Fin n) ℝ (EL × ℝ))
    {U : Set B} (hU : IsOpen U) (e : OpenPartialHomeomorph Z (B × G))
    (hS : e.source = R.quotient ⁻¹' U) (hE : e.target = U ×ˢ (univ : Set G))
    (he : ContMDiffOn IP IL ∞ e.symm e.target)
    (hP : ∀ z ∈ e.source, (e z).1 = R.quotient z)
    (hact : ∀ z ∈ e.source, ∀ g : G, (e (R.action.action g z)).2 = g * (e z).2)
    (y : B) (p : PeriodOneCircleCoordinates G) (v : FL × ℝ) (x : ℝ)
    (hv : v.1 ∈ (chartAt FL y).target) (hu : (chartAt FL y).symm v.1 ∈ U)
    (A : AlternatingFiber (RealCoordinates (2*(m+1))) 2) :
    let F := principalPeriodLift (m := m) e y p
    let T := principalPeriodTimeLift (m := m) e y p
    let DT : ((FL × ℝ) × ℝ) →L[ℝ] (EL × ℝ) := mfderiv IQ IT T (v,x)
    A = (show AlternatingFiber (EL × ℝ) 2 from couplingForm R.quotient R.reduced α (F v,x)).compContinuousLinearMap (DT.comp (principalEuclideanLinearSplit m).toContinuousLinearMap) →
    nativeSignedTopCoefficient (frameWindow m) A =
      ((↑m.factorial : ℝ)⁻¹) * Form.inChart (affineBaseTopForm R β x) y v.1
        (fun i => EuclideanSpace.single i 1) := by
  dsimp only
  intro hTensor
  rw [hTensor]
  exact principalEuclidean_coupling_coefficient R α hα β hβ b hU e hS hE he hP hact y p v x hv hu

end TrueCoefficient

section ExactChartTransport
variable {m : ℕ} {Z : Type*} [TopologicalSpace Z] [ChartedSpace (LevelModel m) Z]
  [IsManifold 𝓘(ℝ,LevelModel m) ∞ Z]
local notation "EL" => LevelModel m
local notation "FL" => ReducedModel m
local notation "V" => RealCoordinates (2*(m+1))
local notation "IV" => 𝓘(ℝ,V)
local notation "IT" => 𝓘(ℝ,EL × ℝ)
local notation "IQ" => (ModelWithCorners.prod (ModelWithCorners.prod 𝓘(ℝ,FL) 𝓘(ℝ,ℝ)) 𝓘(ℝ,ℝ))
local instance (priority := 10) windowCylinderCharts : ChartedSpace (EL × ℝ) (Z × ℝ) :=
  prodChartedSpace EL Z ℝ ℝ
local instance windowCylinderManifold : IsManifold IT ∞ (Z × ℝ) := by
  have h : IsManifold (𝓘(ℝ,EL).prod 𝓘(ℝ,ℝ)) ∞ (Z × ℝ) := inferInstance
  rw [modelWithCornersSelf_prod]
  exact h

omit [IsManifold 𝓘(ℝ,LevelModel m) ∞ Z] in
/-- Exact derivative of the inclusion of the open strip under its
literal Euclidean rechart. -/
theorem rechartedStrip_inclusion_derivative (ε : ℝ) :
    let U := momentOpenStrip Z ε
    let L : (EL × ℝ) ≃L[ℝ] V := (euclideanLastLinearSplit (2*m+1)).symm
    letI := linearRechart (M := U) L
    ∀ z : U, MDifferentiableAt IV IT (Subtype.val : U → Z × ℝ) z ∧
      (mfderiv IV IT (Subtype.val : U → Z × ℝ) z : V →L[ℝ] EL × ℝ) =
        L.symm.toContinuousLinearMap := by
  dsimp only
  let U := momentOpenStrip Z ε
  let L : (EL × ℝ) ≃L[ℝ] V := (euclideanLastLinearSplit (2*m+1)).symm
  letI := linearRechart (M := U) L
  intro z
  have hI := linearRechart_id_derivative L z
  have hI' := hI.1.mdifferentiableAt (by simp : (∞ : ℕ∞ω) ≠ 0)
  have hJ : MDifferentiableAt IT IT (Subtype.val : U → Z × ℝ) z :=
    (contMDiff_subtype_val (I := IT) (U := U) (n := ∞)).mdifferentiableAt (by simp)
  refine ⟨hJ.comp z hI',?_⟩
  have hC := mfderiv_comp z hJ hI'
  change mfderiv IV IT (Subtype.val : U → Z × ℝ) z = _ at hC
  have hCalc :
      (mfderiv IV IT (Subtype.val : U → Z × ℝ) z : V →L[ℝ] EL × ℝ) =
      (mfderiv IT IT (Subtype.val : U → Z × ℝ) z : EL × ℝ →L[ℝ] EL × ℝ).comp
        (mfderiv IV IT (id : U → U) z : V →L[ℝ] EL × ℝ) := hC
  rw [opens_subtype_val_mfderiv U z,hI.2] at hCalc
  exact hCalc

/-- Literal true chart-function agreement supplies the derivative
identity needed for the coupling tensor, rather than an unexplained
hypothesis identifying the two Jacobians. -/
theorem rechartedStrip_auxiliary_pullback_exact
    (ε : ℝ) (A₀ : Form (EL × ℝ) (Z × ℝ) 2) :
    let U := momentOpenStrip Z ε
    let L : (EL × ℝ) ≃L[ℝ] V := (euclideanLastLinearSplit (2*m+1)).symm
    letI := linearRechart (M := U) L
    letI := linearRechart_isManifold (M := U) L
    ∀ (W : SymplecticForm V U)
      (_hW : ∀ z : U, (show AlternatingFiber V 2 from W.form z) =
        (show AlternatingFiber (EL × ℝ) 2 from A₀ z.val).compContinuousLinearMap L.symm.toContinuousLinearMap)
      (e : OpenPartialHomeomorph V U) (_he : ContMDiffOn IV IV ∞ e e.source)
      (T : ((FL × ℝ) × ℝ) → Z × ℝ) (z : V) (_hz : z ∈ e.source)
      (_hpoint : EqOn ((Subtype.val : U → Z × ℝ) ∘ e)
        (T ∘ principalEuclideanLinearSplit m) e.source)
      (_hT : MDifferentiableAt IQ IT T (principalEuclideanLinearSplit m z)),
      (show AlternatingFiber V 2 from Form.pullback e W.form z) =
        (show AlternatingFiber (EL × ℝ) 2 from A₀ (T (principalEuclideanLinearSplit m z))).compContinuousLinearMap ((mfderiv IQ IT T (principalEuclideanLinearSplit m z) :
            ((FL × ℝ) × ℝ) →L[ℝ] EL × ℝ).comp (principalEuclideanLinearSplit m).toContinuousLinearMap) := by
  dsimp only
  let U := momentOpenStrip Z ε
  let L : (EL × ℝ) ≃L[ℝ] V := (euclideanLastLinearSplit (2*m+1)).symm
  letI := linearRechart (M := U) L
  letI := linearRechart_isManifold (M := U) L
  intro W hW e he T z hz hpoint hT
  let S := principalEuclideanLinearSplit m
  let f : U → Z × ℝ := Subtype.val
  have hF := rechartedStrip_inclusion_derivative (m := m) ε (e z)
  have hE : MDifferentiableAt IV IV e z :=
    (he.contMDiffAt (e.open_source.mem_nhds hz)).mdifferentiableAt (by simp)
  let S₁ := (ContinuousLinearMap.fst ℝ FL ℝ).comp
    ((ContinuousLinearMap.fst ℝ (FL × ℝ) ℝ).comp S.toContinuousLinearMap)
  let S₂ := (ContinuousLinearMap.snd ℝ FL ℝ).comp
    ((ContinuousLinearMap.fst ℝ (FL × ℝ) ℝ).comp S.toContinuousLinearMap)
  let S₃ := (ContinuousLinearMap.snd ℝ (FL × ℝ) ℝ).comp S.toContinuousLinearMap
  have h1 := S₁.hasMFDerivAt (x := z)
  have h2 := S₂.hasMFDerivAt (x := z)
  have h3 := S₃.hasMFDerivAt (x := z)
  have hProd := (h1.prodMk h2).prodMk h3
  have hS : MDifferentiableAt IV IQ S z := hProd.mdifferentiableAt
  have hSD : (mfderiv IV IQ S z : V →L[ℝ] (FL × ℝ) × ℝ) = S.toContinuousLinearMap := by
    have h' : (mfderiv IV IQ S z : V →L[ℝ] (FL × ℝ) × ℝ) = (S₁.prod S₂).prod S₃ :=
      hProd.mfderiv
    rw [h']
    rfl
  have h₁ := mfderiv_comp z hF.1 hE
  have h₂ := mfderiv_comp z hT hS
  have hEq := hpoint.eventuallyEq_of_mem (e.open_source.mem_nhds hz)
  have hJac : L.symm.toContinuousLinearMap.comp (mfderiv IV IV e z) =
    (mfderiv IQ IT T (S z)).comp S.toContinuousLinearMap := by
    rw [← hF.2,← h₁,hEq.mfderiv_eq,h₂,hSD]
  unfold Form.pullback
  rw [hW]
  change ((show AlternatingFiber (EL × ℝ) 2 from A₀ (f (e z))).compContinuousLinearMap
    L.symm.toContinuousLinearMap).compContinuousLinearMap (mfderiv IV IV e z) = _
  have hP : f (e z) = T (S z) := hpoint hz
  have hA : (show AlternatingFiber (EL × ℝ) 2 from A₀ (f (e z))) =
    (show AlternatingFiber (EL × ℝ) 2 from A₀ (T (S z))) :=
      congrArg (fun t : Z × ℝ => (show AlternatingFiber (EL × ℝ) 2 from A₀ t)) hP
  rw [hA]
  have hJ := congrArg (fun J : V →L[ℝ] EL × ℝ =>
    (show AlternatingFiber (EL × ℝ) 2 from A₀ (T (S z))).compContinuousLinearMap J) hJac
  exact hJ

end ExactChartTransport

#print axioms angleLastReorder_preserves_volume
#print axioms principalAngleLastSplit_preserves_volume
#print axioms liouvilleMeasure_principalAngleWindow
#print axioms liouvilleMeasure_principalAngularCut
#print axioms principalWindowCoefficient_of_exactDerivative
#print axioms rechartedStrip_inclusion_derivative
#print axioms rechartedStrip_auxiliary_pullback_exact
end CannasHarness.Smooth.Ch30LocalDHDensity
