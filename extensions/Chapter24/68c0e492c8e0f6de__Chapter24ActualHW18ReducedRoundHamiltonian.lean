import CannasHarness.Chapter24ActualHW18MeridianRoundEnergy
import CannasHarness.Chapter24ActualHW18MeridianSmoothCoordinates
import Mathlib.LinearAlgebra.Dual.Lemmas

/-! The actual round Hamiltonian on T*S², its invariance under the lifted
rotations and its descent in the genuine height-momentum orbit chart. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped Manifold InnerProductSpace
open Bundle Module Function
namespace CannasHarness.Smooth.Ch24HW18

local instance chap24NativeEnergyFinrank : Fact (Module.finrank ℝ Ambient = 2 + 1) := ⟨by simp⟩

def nativeRoundPairing (q : Sphere) : Model →ₗ[ℝ] DualModel where
  toFun v := (innerSL ℝ (sphereInclusionDerivative q v)).comp (sphereInclusionDerivative q)
  map_add' v w := by
    apply ContinuousLinearMap.ext
    intro x
    simp only [ContinuousLinearMap.comp_apply,innerSL_apply_apply,add_apply,
      map_add]
  map_smul' r v := by
    apply ContinuousLinearMap.ext
    intro x
    simp only [ContinuousLinearMap.comp_apply,innerSL_apply_apply,smul_apply,
      map_smul,RingHom.id_apply,smul_eq_mul]

theorem nativeRoundPairing_inj (q : Sphere) : Injective (nativeRoundPairing q) := by
  intro v w h
  let p : Phase := Bundle.TotalSpace.mk' DualModel q (nativeRoundPairing q v)
  apply nativeRoundCovectorDual_unique p
  · intro x
    rfl
  · intro x
    change nativeRoundPairing q v x = ⟪sphereInclusionDerivative q w,sphereInclusionDerivative q x⟫_ℝ
    rw [h]
    rfl

theorem nativeRoundPairing_surj (q : Sphere) : Surjective (nativeRoundPairing q) := by
  let E : Module.Dual ℝ Model ≃ₗ[ℝ] DualModel := LinearMap.toContinuousLinearMap
  letI : FiniteDimensional ℝ DualModel := E.finiteDimensional
  have hf : Module.finrank ℝ Model = Module.finrank ℝ DualModel :=
    (show Module.finrank ℝ Model = Module.finrank ℝ (Module.Dual ℝ Model) by simp).trans E.finrank_eq
  exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hf).mp (nativeRoundPairing_inj q)

def nativeRoundMetricDual (p : Phase) : Model :=
  Classical.choose (nativeRoundPairing_surj p.proj p.snd)

theorem nativeRoundMetricDual_spec (p : Phase) :
    IsNativeRoundCovectorDual p (nativeRoundMetricDual p) := by
  have h : nativeRoundPairing p.proj (nativeRoundMetricDual p) = p.snd :=
    Classical.choose_spec (nativeRoundPairing_surj p.proj p.snd)
  intro w
  exact congrArg (fun L : DualModel => L w) h.symm

def ambientAxialLinearIsometry (g : Circle) : Ambient →ₗᵢ[ℝ] Ambient where
  toLinearMap := (ambientTurnCLM g).toLinearMap
  norm_map' x := by
    change ‖ambientTurn g x‖ = ‖x‖
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [horizontal_norm_split, horizontal_turn,vertical_turn,
      Complex.normSq_mul,Circle.normSq_coe,one_mul,← horizontal_norm_split]

theorem sphereTurnDerivative_cancel_inv (g : Circle) (q : Sphere) (w : Model) :
    sphereTurnDerivative g q (sphereTurnDerivative g⁻¹ (sphereTurn g q) w) = w := by
  have h := sphereTurnDerivative_mul g g⁻¹ (sphereTurn g q)
  rw [mul_inv_cancel,sphereTurnDerivative_one,sphereTurn_inv_apply] at h
  have hh := congrArg (fun A : Model →L[ℝ] Model => A w) h
  exact hh.symm

theorem cotangentTurn_roundMetricDual (g : Circle) (p : Phase) (v : Model)
    (hv : IsNativeRoundCovectorDual p v) :
    IsNativeRoundCovectorDual (cotangentTurn g p) (sphereTurnDerivative g p.proj v) := by
  intro w
  let q := p.proj
  let u := sphereTurnDerivative g⁻¹ (sphereTurn g q) w
  have h₁ : sphereInclusionDerivative (sphereTurn g q) (sphereTurnDerivative g q v) =
      ambientAxialLinearIsometry g (sphereInclusionDerivative q v) :=
    congrArg (fun L : Model →L[ℝ] Ambient => L v) (sphereInclusionDerivative_turn g q)
  have h₂ : sphereInclusionDerivative (sphereTurn g q) w =
      ambientAxialLinearIsometry g (sphereInclusionDerivative q u) := by
    have h := congrArg (fun L : Model →L[ℝ] Ambient => L u) (sphereInclusionDerivative_turn g q)
    change sphereInclusionDerivative (sphereTurn g q) (sphereTurnDerivative g q u) =
      ambientAxialLinearIsometry g (sphereInclusionDerivative q u) at h
    rw [show sphereTurnDerivative g q u = w from sphereTurnDerivative_cancel_inv g q w] at h
    exact h
  change p.snd u = ⟪sphereInclusionDerivative (sphereTurn g q) (sphereTurnDerivative g q v),
    sphereInclusionDerivative (sphereTurn g q) w⟫_ℝ
  rw [h₁,h₂,(ambientAxialLinearIsometry g).inner_map_map]
  exact hv u

def actualSphericalPendulumEnergy (p : Phase) : ℝ :=
  ‖sphereInclusionDerivative p.proj (nativeRoundMetricDual p)‖^2/2 + axialHeight p.proj

theorem actualSphericalPendulumEnergy_turn (g : Circle) (p : Phase) :
    actualSphericalPendulumEnergy (cotangentTurn g p) = actualSphericalPendulumEnergy p := by
  let q := p.proj
  let v := nativeRoundMetricDual p
  have hV : nativeRoundMetricDual (cotangentTurn g p) = sphereTurnDerivative g q v :=
    nativeRoundCovectorDual_unique _ _ _ (nativeRoundMetricDual_spec _)
      (cotangentTurn_roundMetricDual g p v (nativeRoundMetricDual_spec p))
  have hL : sphereInclusionDerivative (sphereTurn g q) (sphereTurnDerivative g q v) =
      ambientAxialLinearIsometry g (sphereInclusionDerivative q v) :=
    congrArg (fun L : Model →L[ℝ] Ambient => L v) (sphereInclusionDerivative_turn g q)
  change ‖sphereInclusionDerivative (sphereTurn g q) (nativeRoundMetricDual (cotangentTurn g p))‖^2/2
      + axialHeight (sphereTurn g q) = ‖sphereInclusionDerivative q v‖^2/2 + axialHeight q
  rw [hV,hL,(ambientAxialLinearIsometry g).norm_map]
  rfl

theorem actualSphericalPendulumEnergy_meridian (t : AxialHeightDomain) (j k : ℝ) :
    actualSphericalPendulumEnergy (meridianCotangentPoint t j k) = sphericalReducedHeightEnergy j t.val k :=
  actualMeridianEnergy_reduces t j k _ (nativeRoundMetricDual_spec _)

theorem actualSphericalPendulumEnergy_descends_height_momentum {j : ℝ} (hj : j ≠ 0)
    (p : MomentumLevel j) :
    let r := actualPendulumReducedHeightMomentum hj (pendulumOrbitProjection p)
    actualSphericalPendulumEnergy p.val = sphericalReducedHeightEnergy j r.1.val r.2 := by
  let s := normalizePendulumLevel hj p
  let z := meridianSliceHeight s
  let k := meridianCoheight s
  change actualSphericalPendulumEnergy p.val = sphericalReducedHeightEnergy j z.val k
  have hP : meridianCotangentPoint z j k = s.val.val :=
    congrArg (fun a : ActualMeridianSlice hj => a.val.val)
      (meridianLevelPoint_inverse hj s)
  calc
    actualSphericalPendulumEnergy p.val = actualSphericalPendulumEnergy s.val.val :=
      (actualSphericalPendulumEnergy_turn (pendulumLevelAzimuth hj p)⁻¹ p.val).symm
    _ = actualSphericalPendulumEnergy (meridianCotangentPoint z j k) := congrArg _ hP.symm
    _ = sphericalReducedHeightEnergy j z.val k := actualSphericalPendulumEnergy_meridian z j k

#print axioms nativeRoundPairing_surj
#print axioms nativeRoundMetricDual_spec
#print axioms actualSphericalPendulumEnergy_turn
#print axioms actualSphericalPendulumEnergy_descends_height_momentum
end CannasHarness.Smooth.Ch24HW18
