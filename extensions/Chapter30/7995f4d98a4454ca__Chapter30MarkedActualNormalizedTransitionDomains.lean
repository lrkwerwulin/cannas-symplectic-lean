import CannasHarness.Chapter30MarkedNormalizedMomentCoordinateJet

/-! For genuine normalized product charts the true native ambient
transition has the signed block shear derivative at the common
center. On the actual zero slice its derivative is identity,
without pretending that the coordinate transition is itself identity. -/

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 650000
set_option maxRecDepth 2048
set_option Elab.async false

noncomputable section
namespace Cannas.ActualCoisotropicAffine
open Set Function Filter
open scoped ContDiff Topology

variable {V F K : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup K] [NormedSpace ℝ K]

/-- Actual centered chart with both native derivative normalizations
relative to its chosen bounded right lift. -/
structure MarkedNormalizedActualMomentChart
    (μ : V → F) (q : V) (a : OpenPartialHomeomorph V (F × K))
    (R : F →L[ℝ] V) (j : K →L[ℝ] V) : Prop where
  centerMem : q ∈ a.source
  centerValue : a q = (0,0)
  momentCoordinate : ∀ z ∈ a.source, μ z = μ q+(a z).1
  forwardSmooth : ContDiffOn ℝ ∞ a a.source
  inverseSmooth : ContDiffOn ℝ ∞ a.symm a.target
  verticalJet : ∀ k : K, fderiv ℝ a q (j k) = (0,k)
  rightLiftJet : ∀ w : F, fderiv ℝ a q (R w) = (w,0)

variable {μ : V → F} {q : V} {j : K →L[ℝ] V}
variable {a₀ a₁ : OpenPartialHomeomorph V (F × K)} {R₀ R₁ : F →L[ℝ] V}

/-- The real ambient transition is smooth and genuinely defined
around zero. It preserves the first coordinate exactly on this
actual open entry, not merely to first order. -/
theorem marked_actual_normalized_transition_forward_geometry
    (_C₀ : MarkedNormalizedActualMomentChart μ q a₀ R₀ j)
    (_C₁ : MarkedNormalizedActualMomentChart μ q a₁ R₁ j) :
    let τ := a₀.symm.trans a₁
    (0,0) ∈ τ.source ∧ τ (0,0) = (0,0) ∧ ContDiffOn ℝ ∞ τ τ.source ∧
      ∀ z ∈ τ.source, (τ z).1 = z.1 :=
  let τ := a₀.symm.trans a₁
  let hDecode : a₀.symm (0,0) = q :=
    (congrArg (fun z : F × K => a₀.symm z) _C₀.centerValue).symm.trans (a₀.left_inv _C₀.centerMem)
  let hTarget : (0,0) ∈ a₀.target := _C₀.centerValue ▸ a₀.map_source _C₀.centerMem
  let hDom : τ.source = a₀.target ∩ a₀.symm ⁻¹' a₁.source :=
    OpenPartialHomeomorph.trans_source _ _
  let hMem : (0,0) ∈ τ.source := Eq.mpr (congrArg (fun U : Set (F × K) => (0,0) ∈ U) hDom)
    ⟨hTarget,Eq.mpr (congrArg (fun z : V => z ∈ a₁.source) hDecode) _C₁.centerMem⟩
  let hz : τ (0,0) = (0,0) := (congrArg (fun z : V => a₁ z) hDecode).trans _C₁.centerValue
  let hTf : ContDiffOn ℝ ∞ τ τ.source :=
    Eq.mpr (congrArg (fun U : Set (F × K) => ContDiffOn ℝ ∞ τ U) hDom)
      (_C₁.forwardSmooth.comp (_C₀.inverseSmooth.mono inter_subset_left) (fun _ hz' => hz'.2))
  ⟨hMem,hz,hTf,fun z hz' =>
    let hz'' : z ∈ a₀.target ∧ a₀.symm z ∈ a₁.source :=
      Eq.mp (congrArg (fun U : Set (F × K) => z ∈ U) hDom) hz' 
    let hM : μ (a₀.symm z) = μ q+z.1 :=
      (_C₀.momentCoordinate _ (a₀.map_target hz''.1)).trans
        (congrArg (fun v : F × K => μ q+v.1) (a₀.right_inv hz''.1))
    add_left_cancel ((_C₁.momentCoordinate _ hz''.2).symm.trans hM)⟩

end Cannas.ActualCoisotropicAffine
