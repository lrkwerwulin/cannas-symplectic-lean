import CannasHarness.Chapter24ActualHW18VaryingMomentumEnergy
import CannasHarness.Chapter06RiemannianSmoothLocalIFT

/-! Genuine native Hamilton dynamics, including the cyclic equation.
The original cotangent Hamiltonian differential is used on all actual
ambient tangent vectors, not just tangent vectors of the momentum
level. The local inverse is proved by a nondegenerate canonical
pairing in the varying-j coordinates. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped Manifold ContDiff Topology
open Set Function Filter Bundle Module
open CannasHarness.Smooth.Ch06RiemannianCoordinates
namespace CannasHarness.Smooth.Ch24HW18

local instance originalMomentumDynamicsFinrank : Fact (Module.finrank ℝ Ambient = 2 + 1) := ⟨by simp⟩
local notation "JF" => 𝓘(ℝ,PendulumVaryingModel)
local notation "IP" => 𝓘(ℝ,PendulumPhaseModel)
local notation "JR" => 𝓘(ℝ,ℝ)
attribute [local instance] nativeModelPhaseIsManifold nativeModelVaryingIsManifold

def sphericalVaryingPairing (v w : PendulumVaryingModel) : ℝ :=
  v.1.1*w.2-w.1.1*v.2 + (v.1.2.1*w.1.2.2-w.1.2.1*v.1.2.2)

theorem sphericalVaryingPairing_left_nondegenerate (v : PendulumVaryingModel)
    (h : ∀ w, sphericalVaryingPairing v w = 0) : v = 0 := by
  have hθ : v.1.1 = 0 := by simpa [sphericalVaryingPairing] using h ((0,(0,0)),1)
  have hj : v.2 = 0 := by simpa [sphericalVaryingPairing] using h ((1,(0,0)),0)
  have hz : v.1.2.1 = 0 := by simpa [sphericalVaryingPairing] using h ((0,(0,1)),0)
  have hk : v.1.2.2 = 0 := by simpa [sphericalVaryingPairing] using h ((0,(1,0)),0)
  exact Prod.ext (Prod.ext hθ (Prod.ext hz hk)) hj

theorem sphericalVaryingPairing_hamiltonian (q w : PendulumVaryingModel) :
    sphericalVaryingPairing (sphericalVaryingHamiltonianVector q) w =
      sphericalVaryingDifferential q w := by
  rw [sphericalVaryingDifferential_eval]
  change sphericalAngularSpeed q.2 q.1.2.1*w.2-w.1.1*0 +
    (pendulumReducedHorizontal q.1.2*w.1.2.2-w.1.2.1*pendulumReducedVertical q.2 q.1.2) = _
  ring

theorem varyingMomentumAngle_mfderiv_bijective (g : Circle) (p : PendulumVaryingCoordinates) :
    Bijective (show PendulumVaryingModel →L[ℝ] PendulumPhaseModel from mfderiv JF IP (varyingMomentumAngle g) p) := by
  let F := varyingMomentumAngle g
  let L : PendulumVaryingModel →L[ℝ] PendulumPhaseModel := mfderiv JF IP F p
  have hKer (v : PendulumVaryingModel) (hv : L v = 0) : v = 0 := by
    apply sphericalVaryingPairing_left_nondegenerate
    intro w
    have h := varyingMomentumAngle_pullback_canonical g p v w
    change Form.eval₂ nativeSphericalPendulumCanonical (F p) (L v) (L w) =
      sphericalVaryingPairing v w at h
    have h0 : Form.eval₂ nativeSphericalPendulumCanonical (F p) 0 (L w) = 0 :=
      (nativeSphericalPendulumCanonical (F p)).map_coord_zero (0 : Fin 2) rfl
    rwa [hv,h0,eq_comm] at h
  have hI : Injective L := by
    intro x y h
    apply sub_eq_zero.mp
    apply hKer
    rw [map_sub,h,sub_self]
  let E : Module.Dual ℝ Model ≃ₗ[ℝ] DualModel := LinearMap.toContinuousLinearMap
  letI : FiniteDimensional ℝ DualModel := E.finiteDimensional
  have hA : finrank ℝ PendulumPhaseModel = 4 := by
    change finrank ℝ (Model × DualModel) = 4
    rw [Module.finrank_prod,← E.finrank_eq]
    simp [Model]
  have hV : finrank ℝ PendulumVaryingModel = 4 := by
    simp [PendulumVaryingModel,PendulumAngularModel,Module.finrank_prod]
  have hs : Surjective L.toLinearMap :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (hV.trans hA.symm)).mp hI
  exact ⟨hI,hs⟩

theorem varyingMomentumAngle_localDiffeomorph (g : Circle) (p : PendulumVaryingCoordinates) :
    IsLocalDiffeomorphAt JF IP ∞ (varyingMomentumAngle g) p := by
  let F := varyingMomentumAngle g
  let L : PendulumVaryingModel →L[ℝ] PendulumPhaseModel := mfderiv JF IP F p
  have hB : Bijective L := varyingMomentumAngle_mfderiv_bijective g p
  have hKer : L.ker = ⊥ := LinearMap.ker_eq_bot.mpr hB.1
  have hRange : L.range = ⊤ := LinearMap.range_eq_top.mpr hB.2
  let e := ContinuousLinearEquiv.ofBijective L hKer hRange
  have hL : L.IsInvertible := ⟨e,ContinuousLinearEquiv.coe_ofBijective _ _ _⟩
  refine real_manifold_localDiffeomorph_from_chart F isOpen_univ
    (varyingMomentumAngle_smooth_native g).contMDiffOn (mem_univ p) ?_
  have hf : MDifferentiableAt JF IP F p :=
    (varyingMomentumAngle_smooth_native g).contMDiffAt.mdifferentiableAt (by simp)
  have h := hf.mfderiv
  have hr : range (JF : PendulumVaryingModel → PendulumVaryingModel) = univ := range_id
  rw [hr,fderivWithin_univ] at h
  change L = fderiv ℝ ((extChartAt IP (F p)) ∘ F ∘ (extChartAt JF p).symm)
    (extChartAt JF p p) at h
  rw [← h]
  exact hL

theorem actualSphericalPendulumEnergy_mdifferentiableAt_angle (g : Circle) (p : PendulumVaryingCoordinates) :
    MDifferentiableAt IP JR actualSphericalPendulumEnergy (varyingMomentumAngle g p) := by
  let F := varyingMomentumAngle g
  let H := actualSphericalPendulumEnergy
  let hLocal := varyingMomentumAngle_localDiffeomorph g p
  let K : Phase → PendulumVaryingCoordinates := hLocal.localInverse
  have hBack : K (F p) = p := hLocal.localInverse_left_inv hLocal.localInverse_mem_target
  have hInv : MDifferentiableAt IP JF K (F p) := hLocal.localInverse_mdifferentiableAt (by simp)
  have hPre : MDifferentiableAt JF JR (H ∘ F) (K (F p)) := by
    rw [hBack]
    exact (varyingMomentumAngle_energy_mfderiv g p).mdifferentiableAt
  have hc := hPre.comp (F p) hInv
  refine hc.congr_of_eventuallyEq ?_
  filter_upwards [hLocal.localInverse_eventuallyEq_right] with y hy
  exact congrArg H hy.symm

def IsActualSphericalPendulumHamiltonianVector (q : Phase) (v : PendulumPhaseModel) : Prop :=
  MDifferentiableAt IP JR actualSphericalPendulumEnergy q ∧
  ∀ w : PendulumPhaseModel,
    Form.eval₂ nativeSphericalPendulumCanonical q v w =
      mfderiv IP JR actualSphericalPendulumEnergy q w

theorem varyingMomentumAngle_hamiltonianVector (g : Circle) (p : PendulumVaryingCoordinates) :
    IsActualSphericalPendulumHamiltonianVector (varyingMomentumAngle g p)
      (mfderiv JF IP (varyingMomentumAngle g) p (sphericalVaryingHamiltonianVector (includeVaryingCoordinates p))) := by
  let F := varyingMomentumAngle g
  let L : PendulumVaryingModel →L[ℝ] PendulumPhaseModel := mfderiv JF IP F p
  let D : PendulumPhaseModel →L[ℝ] ℝ := mfderiv IP JR actualSphericalPendulumEnergy (F p)
  let x := includeVaryingCoordinates p
  let X := sphericalVaryingHamiltonianVector x
  have hH := actualSphericalPendulumEnergy_mdifferentiableAt_angle g p
  refine ⟨hH,?_⟩
  intro w
  obtain ⟨u,hu⟩ := (varyingMomentumAngle_mfderiv_bijective g p).2 w
  change L u = w at hu
  have hF : MDifferentiableAt JF IP F p :=
    (varyingMomentumAngle_smooth_native g).contMDiffAt.mdifferentiableAt (by simp)
  have hd : sphericalVaryingDifferential x = D.comp L :=
    (varyingMomentumAngle_energy_mfderiv g p).mfderiv.symm.trans (mfderiv_comp p hH hF)
  have hP := varyingMomentumAngle_pullback_canonical g p X u
  change Form.eval₂ nativeSphericalPendulumCanonical (F p) (L X) (L u) =
    sphericalVaryingPairing X u at hP
  change Form.eval₂ nativeSphericalPendulumCanonical (F p) (L X) w = D w
  rw [← hu,hP,sphericalVaryingPairing_hamiltonian,hd,ContinuousLinearMap.comp_apply]

theorem varyingMomentumAngle_hamiltonianVector_unique (g : Circle) (p : PendulumVaryingCoordinates)
    (v : PendulumPhaseModel) :
    IsActualSphericalPendulumHamiltonianVector (varyingMomentumAngle g p) v →
      v = (mfderiv JF IP (varyingMomentumAngle g) p
        (sphericalVaryingHamiltonianVector (includeVaryingCoordinates p))) := by
  intro h
  let F := varyingMomentumAngle g
  let L : PendulumVaryingModel →L[ℝ] PendulumPhaseModel := mfderiv JF IP F p
  let X := sphericalVaryingHamiltonianVector (includeVaryingCoordinates p)
  obtain ⟨y,hy⟩ := (varyingMomentumAngle_mfderiv_bijective g p).2 v
  change L y = v at hy
  have hX := varyingMomentumAngle_hamiltonianVector g p
  have hEqual (w : PendulumVaryingModel) :
      sphericalVaryingPairing y w = sphericalVaryingPairing X w := by
    have ha := varyingMomentumAngle_pullback_canonical g p y w
    have hb := varyingMomentumAngle_pullback_canonical g p X w
    change Form.eval₂ nativeSphericalPendulumCanonical (F p) (L y) (L w) =
      sphericalVaryingPairing y w at ha
    change Form.eval₂ nativeSphericalPendulumCanonical (F p) (L X) (L w) =
      sphericalVaryingPairing X w at hb
    have hc := (h.2 (L w)).trans ((hX.2 (L w)).symm)
    rw [hy] at ha
    exact ha.symm.trans (hc.trans hb)
  have hY : y = X := by
    apply sub_eq_zero.mp
    apply sphericalVaryingPairing_left_nondegenerate
    intro w
    have hs : sphericalVaryingPairing (y-X) w =
        sphericalVaryingPairing y w-sphericalVaryingPairing X w := by
      simp only [sphericalVaryingPairing,Prod.fst_sub,Prod.snd_sub]
      ring
    rw [hs,hEqual,sub_self]
  exact hy.symm.trans (congrArg (fun a => L a) hY)

#print axioms varyingMomentumAngle_mfderiv_bijective
#print axioms varyingMomentumAngle_localDiffeomorph
#print axioms actualSphericalPendulumEnergy_mdifferentiableAt_angle
#print axioms varyingMomentumAngle_hamiltonianVector
#print axioms varyingMomentumAngle_hamiltonianVector_unique
end CannasHarness.Smooth.Ch24HW18
