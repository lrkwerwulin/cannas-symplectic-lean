import CannasHarness.Chapter30ActualCompactPhysicalMoserSuspension
import CannasHarness.Chapter30ActualSmoothCompleteAutonomousFlow

/-! The genuine signed inverse field is equivariant under the
literal lifted phase on the same small band. The autonomous
suspension inherits this covariance with its unchanged mask.
Actual complete-flow equivariance is then native ODE uniqueness. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4700000
noncomputable section
open Set Function Topology Manifold
open scoped Manifold ContDiff
namespace CannasHarness.Smooth.Ch30ActualFullSignedBand
open Ch30NativeChern Ch30BookCircle Ch30ActualBasicBand Ch30ActualCompactMoser Ch27NativeCompactFlow
open CannasHarness.Chapter28ActualNativeMoserInverseField

variable {F P : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace P] [ChartedSpace F P]
local notation "VM" => (F×ℝ)
local notation "VS" => (ℝ×VM)
local notation "IR" => 𝓘(ℝ,ℝ)
local notation "IJ" => 𝓘(ℝ,VM)
local notation "IS" => 𝓘(ℝ,VS)
local notation:max "Clock(" r ")" => BookNativeMomentClock r
local notation:max "Band(" r ")" => P×Clock(r)
local notation:max "Space(" r ")" => ℝ×Band(r)
variable {r : ℝ} {act : SmoothAction StockCircleModel Circle F P}
local notation "Data" => ActualNativeClockMoserData r act
local notation:max "Family(" B ")" => actualNativeAffineClockMoserPair (ActualNativeClockMoserData.endpoint (B:Data))
  (ActualNativeClockMoserData.primitive (B:Data))

/-- The original phase acts on the first factor of the actual
physical band, and leaves the Moser parameter fixed as well. -/
def actualNativePhysicalMoserPhase (act : SmoothAction StockCircleModel Circle F P) (r : ℝ)
    (g : Circle) (x : Space(r)) : Space(r) :=
  (x.1,(actualNativeStockClockAction act r).action g x.2)

theorem actual_native_physical_moser_phase_smooth (g : Circle) :
    ContMDiff IS IS ∞ (actualNativePhysicalMoserPhase act r g) := by
  have h := actual_native_stock_band_action_element_smooth (actualNativeStockClockAction act r) g
  rw [modelWithCornersSelf_prod (E:=ℝ) (F:=VM)]
  exact contMDiff_fst.prodMk (h.comp contMDiff_snd)

theorem actual_native_physical_moser_phase_jet (g : Circle) (x : Space(r)) :
    (show VS→L[ℝ] VS from mfderiv IS IS (actualNativePhysicalMoserPhase act r g) x)=
      (ContinuousLinearMap.id ℝ ℝ).prodMap
        (show VM→L[ℝ]VM from mfderiv IJ IJ ((actualNativeStockClockAction act r).action g) x.2) := by
  let f := (actualNativeStockClockAction act r).action g
  have hf := (actual_native_stock_band_action_element_smooth (actualNativeStockClockAction act r) g).mdifferentiableAt
    (by simp) (x:=x.2)
  rw [modelWithCornersSelf_prod (E:=ℝ) (F:=VM)]
  change (show VS→L[ℝ]VS from mfderiv (ModelWithCorners.prod IR IJ) (ModelWithCorners.prod IR IJ) (Prod.map id f) x)=_
  rw [mfderiv_prodMap (mdifferentiableAt_id (I:=IR)) hf,mfderiv_id]
  rfl

/-- The actual band action has the literal inverse group element,
so its original derivative is surjective at each point. -/
def actualNativeBandPhaseDiffeomorph (g : Circle) : Diffeomorph IJ IJ (Band(r)) (Band(r)) ∞ := by
  let ψ := actualNativeStockClockAction act r
  refine ⟨⟨ψ.action g,ψ.action g⁻¹,?_,?_⟩,
    actual_native_stock_band_action_element_smooth ψ g,actual_native_stock_band_action_element_smooth ψ g⁻¹⟩
  · intro x
    rw [←ψ.mul,inv_mul_cancel,ψ.one]
  · intro x
    rw [←ψ.mul,mul_inv_cancel,ψ.one]

variable [FiniteDimensional ℝ F] [IsManifold 𝓘(ℝ,F) ∞ P]

theorem actual_native_compact_physical_moser_suspension_covariant
    (B : Data) (g : Circle) (x : Space(r)) :
    (show VS→L[ℝ]VS from mfderiv IS IS (actualNativePhysicalMoserPhase act r g) x)
      ((actualNativeCompactPhysicalMoserSuspension B).atPoint x)=
      (actualNativeCompactPhysicalMoserSuspension B).atPoint (actualNativePhysicalMoserPhase act r g x) := by
  let f := (actualNativeStockClockAction act r).action g
  let D : VM→L[ℝ]VM := mfderiv IJ IJ f x.2
  let Y := actualNativeMoserInverseField (Family(B)) B.primitive
  let k := actualNativeMoserPhysicalBump B.positive x.2.2.val
  let v := actualMoserClockWeight x.1
  rw [actual_native_physical_moser_phase_jet,
    actual_native_compact_physical_suspension_coefficients,actual_native_compact_physical_suspension_coefficients]
  change (k*v,D (k • v • Y x.1 x.2))=(k*v,k • v • Y x.1 (f x.2))
  by_cases ht : x.1∈Icc (-1:ℝ) 2
  · let d := actualNativeBandPhaseDiffeomorph (act:=act) (r:=r) g
    have hS : Surjective D := (d.mfderivToContinuousLinearEquiv (by simp) x.2).surjective
    have hY : D (Y x.1 x.2)=Y x.1 (f x.2) :=
      actual_native_moser_inverse_covariant_of_pullbacks (Family(B)) B.primitive x.1 x.2 f
        (actual_native_clock_moser_affine_phase_invariant B x.1 g) (B.primitiveInvariant g)
        (B.nondegenerate x.1 ht x.2) (B.nondegenerate x.1 ht (f x.2)) hS
    rw [map_smul,map_smul,hY]
  · have hv : v=0 := actual_moser_clock_weight_zero_off x.1 (fun h=>ht
      ⟨by linarith [h.1],by linarith [h.2]⟩)
    rw [hv]
    simp

/-- No equivariant flow is assumed; actual equivariance is a
consequence of covariance and uniqueness of complete integral
curves for the original masked suspension. -/
theorem actual_native_compact_physical_moser_flow_phase [T2Space P]
    (B : Data) (Φ : ActualNativeCompleteFlow (actualNativeCompactPhysicalMoserSuspension B))
    (g : Circle) (x : Space(r)) (u : ℝ) :
    Φ.eval (actualNativePhysicalMoserPhase act r g x,u)=
      actualNativePhysicalMoserPhase act r g (Φ.eval (x,u)) := by
  let V := actualNativeCompactPhysicalMoserSuspension B
  let f := actualNativePhysicalMoserPhase act r g
  let γ (s : ℝ) := Φ.eval (f x,s)
  let η (s : ℝ) := f (Φ.eval (x,s))
  have hγ : IsMIntegralCurve (I:=IS) γ V.atPoint := Φ.derivative (f x)
  have hη : IsMIntegralCurve (I:=IS) η V.atPoint := by
    intro s
    let p := Φ.eval (x,s)
    let D : VS→L[ℝ]VS := mfderiv IS IS f p
    have hD : HasMFDerivAt IS IS f p D :=
      ((actual_native_physical_moser_phase_smooth (act:=act) (r:=r) g).mdifferentiableAt (by simp)).hasMFDerivAt
    have h := hD.comp s (Φ.derivative x s)
    have he : D.comp ((1:ℝ→L[ℝ]ℝ).smulRight (V.atPoint p)) =
        (1:ℝ→L[ℝ]ℝ).smulRight (V.atPoint (f p)) := by
      apply ContinuousLinearMap.ext
      intro t
      change D (t • V.atPoint p)=t • V.atPoint (f p)
      rw [D.map_smul,show D (V.atPoint p)=V.atPoint (f p) from
        actual_native_compact_physical_moser_suspension_covariant B g p]
    exact h.congr_mfderiv he
  have h0 : γ 0=η 0 := by simp [γ,η,Φ.zero]
  exact congrFun (isMIntegralCurve_Ioo_eq_of_contMDiff_boundaryless
    (V.smooth.of_le (by simp)) hγ hη h0) u

#print axioms actual_native_physical_moser_phase_jet
#print axioms actual_native_compact_physical_moser_suspension_covariant
#print axioms actual_native_compact_physical_moser_flow_phase
end CannasHarness.Smooth.Ch30ActualFullSignedBand
