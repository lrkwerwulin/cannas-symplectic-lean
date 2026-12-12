import CannasHarness.Chapter24ActualHW18AngularTautological
import CannasHarness.Chapter16LocalExteriorCalculus

/-! Native smooth one-form on the actual spherical-pendulum phase and true
exterior derivative, not a supplied smoothness certificate. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped Manifold ContDiff Topology
open Bundle Function Filter ContinuousAlternatingMap
namespace CannasHarness.Smooth.Ch24HW18

local instance ch24NativeFormFinrank : Fact (Module.finrank ℝ Ambient = 2 + 1) := ⟨by simp⟩
abbrev PendulumPhaseModel := Model × DualModel
local notation "IS" => 𝓡 2
local notation "IP" => 𝓘(ℝ,PendulumPhaseModel)
local notation "JD" => 𝓘(ℝ,PendulumPhaseModel →L[ℝ] Model)
local notation "JL" => 𝓘(ℝ,PendulumPhaseModel →L[ℝ] ℝ)
local notation "JX" => 𝓘(ℝ,Model →L[ℝ] ℝ)

theorem pendulumPhaseModel_withCorners : IP = PhaseI := modelWithCornersSelf_prod

instance actualPendulumPhaseCharts : ChartedSpace PendulumPhaseModel Phase := by
  change ChartedSpace (ModelProd Model DualModel) Phase
  infer_instance

theorem nativeModelPhaseIsManifold : IsManifold IP ∞ Phase := by
  rw [pendulumPhaseModel_withCorners]
  exact actualPhaseIsManifold

attribute [local instance] nativeModelPhaseIsManifold

def scalarOneAlt (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    (E →L[ℝ] ℝ) →L[ℝ] E [⋀^Fin 1]→L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := fun L => ContinuousAlternatingMap.ofSubsingleton ℝ E ℝ (0 : Fin 1) L
      map_add' := by
        intro L R
        apply ContinuousAlternatingMap.ext
        intro x
        rfl
      map_smul' := by
        intro s L
        apply ContinuousAlternatingMap.ext
        intro x
        rfl }
    1 (by
      intro L
      change ‖ContinuousAlternatingMap.ofSubsingleton ℝ E ℝ (0 : Fin 1) L‖ ≤ 1 * ‖L‖
      rw [norm_ofSubsingleton,one_mul])

def nativeSphericalPendulumLiouville : Form PendulumPhaseModel Phase 1 :=
  fun p => scalarOneAlt PendulumPhaseModel (nativePendulumTautological p)

def nativeSphericalPendulumCanonical : Form PendulumPhaseModel Phase 2 :=
  -Form.exteriorDerivative nativeSphericalPendulumLiouville

private theorem phaseModel_tangentSymmL_id (x₀ x : PendulumPhaseModel) :
    (trivializationAt PendulumPhaseModel (TangentSpace IP) x₀).symmL ℝ x =
      ContinuousLinearMap.id ℝ PendulumPhaseModel := by
  let e := trivializationAt PendulumPhaseModel (TangentSpace IP) x₀
  have hx : x ∈ e.baseSet := by
    change x ∈ (trivializationAt PendulumPhaseModel (TangentSpace IP) x₀).baseSet
    rw [TangentBundle.trivializationAt_baseSet]
    simp
  have he : e.continuousLinearMapAt ℝ x = ContinuousLinearMap.id ℝ PendulumPhaseModel := by
    apply ContinuousLinearMap.ext
    intro v
    change e.continuousLinearMapAt ℝ x v = v
    rw [Bundle.Trivialization.continuousLinearMapAt_apply_of_mem ℝ e hx]
    exact congrArg Prod.snd (trivializationAt_model_space_apply
      (⟨x,v⟩ : TangentBundle IP PendulumPhaseModel) x₀)
  apply ContinuousLinearMap.ext
  intro v
  have h := e.symmL_continuousLinearMapAt (R := ℝ) hx v
  rw [he] at h
  exact h

set_option maxHeartbeats 1100000 in
theorem nativeSphericalPendulumLiouville_smooth :
    nativeSphericalPendulumLiouville.IsSmooth := by
  intro p₀ y₀ hy₀
  let c := chartAt PendulumPhaseModel p₀
  let f : PendulumPhaseModel → Phase := c.symm
  let P : Phase → Sphere := fun q => q.proj
  let b := P ∘ f
  let d : PendulumPhaseModel → PendulumPhaseModel →L[ℝ] Model := fun y => mfderiv IP IS b y
  let e := trivializationAt Model (TangentSpace IS) (b y₀)
  have hP : ContMDiff IP IS ∞ P := by
    rw [pendulumPhaseModel_withCorners]
    exact actualPhaseProjection_smooth
  have hf (y : PendulumPhaseModel) (hy : y ∈ c.target) :
      ContMDiffAt IP IP ∞ f y :=
    (contMDiffOn_chart_symm (I := IP) y hy).contMDiffAt (c.open_target.mem_nhds hy)
  have hb : ContMDiffAt IP IS ∞ b y₀ := hP.contMDiffAt.comp y₀ (hf y₀ hy₀)
  have hd : ContMDiffAt IP JD ∞ (inTangentCoordinates IP IS id b d y₀) y₀ :=
    hb.mfderiv_const (show (∞ : ℕ∞ω) + 1 ≤ ∞ by simp)
  have hcoords : inTangentCoordinates IP IS id b d y₀ =
      (fun y => (e.continuousLinearMapAt ℝ (b y)).comp (d y)) := by
    funext y
    unfold inTangentCoordinates ContinuousLinearMap.inCoordinates
    change (e.continuousLinearMapAt ℝ (b y)).comp ((d y).comp
      ((trivializationAt PendulumPhaseModel (TangentSpace IP) y₀).symmL ℝ y)) = _
    rw [phaseModel_tangentSymmL_id]
    apply ContinuousLinearMap.ext
    intro v
    rfl
  have hD : ContMDiffAt IP JD ∞ (fun y => (e.continuousLinearMapAt ℝ (b y)).comp (d y)) y₀ := by
    rw [← hcoords]
    exact hd
  let ξ : PendulumPhaseModel → DualModel := fun y =>
    ContinuousLinearMap.inCoordinates Model (TangentSpace IS) ℝ (Bundle.Trivial Sphere ℝ)
      (b y₀) (b y) (b y₀) (b y) (f y).snd
  have hF : ContMDiffAt IP PhaseI ∞ f y₀ := by
    rw [← pendulumPhaseModel_withCorners]
    exact hf y₀ hy₀
  have hξ : ContMDiffAt IP JX ∞ ξ y₀ :=
    ((contMDiffAt_hom_bundle f).mp hF).2
  have hLf : ContMDiffAt IP JL ∞ (fun y => (show Model →L[ℝ] ℝ from (f y).snd).comp (d y)) y₀ := by
    refine (hξ.clm_comp hD).congr_of_eventuallyEq ?_
    have hbase : ∀ᶠ y in 𝓝 y₀, b y ∈ e.baseSet :=
      hb.continuousAt (e.open_baseSet.mem_nhds (mem_baseSet_trivializationAt _ _ _))
    filter_upwards [hbase] with y hy
    apply ContinuousLinearMap.ext
    intro v
    change (f y).snd (d y v) =
      (Bundle.Trivial.trivialization Sphere ℝ).continuousLinearMapAt ℝ (b y)
        ((f y).snd (e.symmL ℝ (b y) (e.continuousLinearMapAt ℝ (b y) (d y v))))
    rw [Bundle.Trivial.continuousLinearMapAt_trivialization,e.symmL_continuousLinearMapAt hy]
    rfl
  have hca : ContDiff ℝ ∞ (scalarOneAlt PendulumPhaseModel :
      (PendulumPhaseModel →L[ℝ] ℝ) → PendulumPhaseModel [⋀^Fin 1]→L[ℝ] ℝ) :=
    ContinuousLinearMap.contDiff _
  have hAlt : ContDiffAt ℝ ∞ (fun y => scalarOneAlt PendulumPhaseModel ((show Model →L[ℝ] ℝ from (f y).snd).comp (d y))) y₀ :=
    hca.contDiffAt.comp y₀ hLf.contDiffAt
  have hEq (y : PendulumPhaseModel) (hy : y ∈ c.target) :
      Form.inChart nativeSphericalPendulumLiouville p₀ y =
        scalarOneAlt PendulumPhaseModel ((show Model →L[ℝ] ℝ from (f y).snd).comp (d y)) := by
    have h1 : MDifferentiableAt IP IS P (f y) := hP.contMDiffAt.mdifferentiableAt (by simp)
    have h2 : MDifferentiableAt IP IP f y := (hf y hy).mdifferentiableAt (by simp)
    have hComp := mfderiv_comp y h1 h2
    change d y = (mfderiv IP IS P (f y)).comp (mfderiv IP IP f y) at hComp
    have hProj : mfderiv IP IS P (f y) = mfderiv PhaseI IS P (f y) := by
      rw [pendulumPhaseModel_withCorners]
    rw [hProj] at hComp
    apply ContinuousAlternatingMap.ext
    intro v
    change (f y).snd (mfderiv PhaseI IS P (f y) (mfderiv IP IP f y (v 0))) =
      (f y).snd (d y (v 0))
    rw [hComp]
    rfl
  exact hAlt.contDiffWithinAt.congr (fun y hy => hEq y hy) (hEq y₀ hy₀)

#print axioms nativeSphericalPendulumLiouville_smooth
end CannasHarness.Smooth.Ch24HW18
