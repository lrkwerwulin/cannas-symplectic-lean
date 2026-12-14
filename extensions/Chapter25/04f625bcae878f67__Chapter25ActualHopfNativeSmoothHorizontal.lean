import CannasHarness.Chapter25ActualHopfNativeConnectionSplit
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv

/-! The real covector and horizontal projector already constructed on the
original round Hopf bundle are actually C∞. Evaluate the same covector
by the native tangent map of the exact original two-point potential
with the first point frozen. Differentiate the true joint original
radian orbit at zero for the smooth generator. In the actual tangent
trivializations these give the same smooth horizontal projector. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4000000
noncomputable section

namespace CannasHarness.Chapter25ActualHopfNativeSmoothHorizontal
open Set Function Filter Bundle
open scoped ContDiff Manifold Topology Bundle
open CannasHarness.Smooth.Ch11ActualS3Stereo
open CannasHarness.Chapter25ActualHopfRoundProjection
open CannasHarness.Chapter25ActualHopfNativeRoundMap
open CannasHarness.Chapter25ActualHopfNativeCaps (hopfS3_contMDiffAt_of_val)
open CannasHarness.Chapter25ActualHopfNativeCapPhase (actualHopfS3_val_contMDiff)
open CannasHarness.Chapter25ActualHopfNativeVerticalKernel
open CannasHarness.Chapter25ActualHopfNativeConnectionSplit

attribute [local instance] hopfS3ChartedSpace hopfS3_real_isManifold
local notation "IT" => 𝓘(ℝ,X3)
local notation "IR" => 𝓘(ℝ,ℝ)
local notation "IW" => 𝓘(ℝ,ComplexPair)
local notation "ITT" => ModelWithCorners.prod IT IT
local notation "ITR" => ModelWithCorners.prod IT IR
local notation "ITB" => ModelWithCorners.tangent IT
local notation "TB" => TangentBundle IT HopfS3

/-- Actual vertical slot of the native tangent to the two-point space.
Holding the first point fixed gives zero in the first slot. -/
private def actualHopfPotentialInputJet (p : TB) :
    TangentBundle ITT (HopfS3 × HopfS3) :=
  (equivTangentBundleProd IT HopfS3 IT HopfS3).symm (Bundle.zeroSection X3 (TangentSpace IT) p.1,p)

private theorem actualHopfPotentialInputJet_contMDiff :
    ContMDiff ITB (ModelWithCorners.tangent ITT) ∞ actualHopfPotentialInputJet :=
  contMDiff_equivTangentBundleProd_symm.comp
    (((contMDiff_zeroSection ℝ (TangentSpace IT : HopfS3 → Type)).comp (contMDiff_proj (TangentSpace IT))).prodMk contMDiff_id)

private theorem actualHopfPotentialInputJet_formula (p : TB) :
    (tangentMap ITT IR (Function.uncurry actualHopfConnectionPotential)
      (actualHopfPotentialInputJet p)).2 = actualHopfConnection p.1 p.2 := by
  have hF : MDifferentiableAt ITT IR (Function.uncurry actualHopfConnectionPotential) (p.1,p.1) :=
    actualHopfConnectionPotential_joint_contMDiff.mdifferentiableAt (by simp)
  have hi : MDifferentiableAt IT ITT (fun z : HopfS3 => (p.1,z)) p.1 :=
    mdifferentiableAt_const.prodMk mdifferentiableAt_id
  have h := mfderiv_comp_apply p.1 hF hi p.2
  rw [mfderiv_prod_right] at h
  exact h.symm

/-- Fibrewise evaluation of the same covector is genuinely smooth on the
native tangent bundle, not only in each individual vector space. -/
theorem actualHopfConnectionEvaluation_contMDiff :
    ContMDiff ITB IR ∞ (fun p : TB => actualHopfConnection p.1 p.2) := by
  have hF : ContMDiff (ModelWithCorners.tangent ITT) (ModelWithCorners.tangent IR) ∞
      (tangentMap ITT IR (Function.uncurry actualHopfConnectionPotential)) :=
    actualHopfConnectionPotential_joint_contMDiff.contMDiff_tangentMap (by simp)
  have hs : ContMDiff (ModelWithCorners.tangent IR) IR ∞
      (fun p : TangentBundle IR ℝ => (p.2 : ℝ)) := by
    have hp : ContMDiff (ModelWithCorners.tangent IR) (ModelWithCorners.prod IR IR) ∞
        (tangentBundleModelSpaceHomeomorph IR : TangentBundle IR ℝ → ModelProd ℝ ℝ) :=
      contMDiff_tangentBundleModelSpaceHomeomorph
    have hq : ContMDiff (ModelWithCorners.prod IR IR) IR ∞ (fun p : ModelProd ℝ ℝ => p.2) := by
      rw [← modelWithCornersSelf_prod]
      exact (ContinuousLinearMap.snd ℝ ℝ ℝ).contDiff.contMDiff
    exact hq.comp hp
  have he : (fun p : TangentBundle IR ℝ => (p.2 : ℝ)) ∘
      (tangentMap ITT IR (Function.uncurry actualHopfConnectionPotential) ∘ actualHopfPotentialInputJet) =
      fun p : TB => actualHopfConnection p.1 p.2 :=
    funext actualHopfPotentialInputJet_formula
  exact he ▸ hs.comp (hF.comp actualHopfPotentialInputJet_contMDiff)

def actualHopfJointRadianOrbit (p : HopfS3 × ℝ) : HopfS3 :=
  actualHopfRadianOrbit p.1 p.2

theorem actualHopfJointRadianOrbit_contMDiff : ContMDiff ITR IT ∞ actualHopfJointRadianOrbit := by
  let f : ComplexPair × ℝ → ComplexPair :=
    fun p i => Complex.exp ((p.2 : ℂ) * Complex.I) * p.1 i
  have hx : ContDiff ℝ ∞ (fun t : ℝ => Complex.exp ((t : ℂ) * Complex.I)) :=
    (Complex.contDiff_exp (𝕜 := ℝ)).comp (Complex.ofRealCLM.contDiff.mul contDiff_const)
  have hf : ContDiff ℝ ∞ f := by
    apply contDiff_pi.mpr
    intro i
    exact (hx.comp contDiff_snd).mul
      ((ContinuousLinearMap.proj i : ComplexPair →L[ℝ] ℂ).contDiff.comp contDiff_fst)
  have h : ContMDiff ITR IW ∞ (fun p : HopfS3 × ℝ => f (p.1.val,p.2)) :=
    hf.contMDiff.comp ((actualHopfS3_val_contMDiff.comp contMDiff_fst).prodMk_space contMDiff_snd)
  have he : (fun p : HopfS3 × ℝ => f (p.1.val,p.2)) = fun p => (actualHopfJointRadianOrbit p).val :=
    funext fun p => funext fun i => (actualHopfRadianOrbit_coordinate p.1 p.2 i).symm
  have hv : ContMDiff ITR IW ∞ (fun p => (actualHopfJointRadianOrbit p).val) := he ▸ h
  have hc : Continuous actualHopfJointRadianOrbit :=
    hv.continuous.subtype_mk (fun p => (actualHopfJointRadianOrbit p).property)
  intro p
  exact hopfS3_contMDiffAt_of_val p hc.continuousAt hv.contMDiffAt

private def actualHopfOrbitInputJet (z : HopfS3) : TangentBundle ITR (HopfS3 × ℝ) :=
  (equivTangentBundleProd IT HopfS3 IR ℝ).symm
    (Bundle.zeroSection X3 (TangentSpace IT) z,(⟨(0 : ℝ),(1 : ℝ)⟩ : TangentBundle IR ℝ))

private theorem actualHopfOrbitInputJet_contMDiff :
    ContMDiff IT (ModelWithCorners.tangent ITR) ∞ actualHopfOrbitInputJet :=
  contMDiff_equivTangentBundleProd_symm.comp
    ((contMDiff_zeroSection ℝ (TangentSpace IT : HopfS3 → Type)).prodMk contMDiff_const)

private theorem actualHopfOrbitInputJet_formula (z : HopfS3) :
    tangentMap ITR IT actualHopfJointRadianOrbit (actualHopfOrbitInputJet z) =
      (⟨z,actualHopfVerticalGenerator z⟩ : TB) := by
  have hF : MDifferentiableAt ITR IT actualHopfJointRadianOrbit (z,0) :=
    actualHopfJointRadianOrbit_contMDiff.mdifferentiableAt (by simp)
  have hi : MDifferentiableAt IR ITR (fun t : ℝ => (z,t)) (0 : ℝ) :=
    mdifferentiableAt_const.prodMk mdifferentiableAt_id
  have h := mfderiv_comp_apply (0 : ℝ) hF hi (1 : ℝ)
  rw [mfderiv_prod_right] at h
  change (⟨actualHopfRadianOrbit z 0,mfderiv ITR IT actualHopfJointRadianOrbit (z,0)
        ((0 : X3),(1 : ℝ))⟩ : TB) =
    ⟨z,actualHopfVerticalGenerator z⟩
  exact congrArg₂ (fun (x : HopfS3) (v : X3) => (⟨x,v⟩ : TB)) (actualHopfRadianOrbit_zero z) h.symm

theorem actualHopfVerticalSection_contMDiff :
    ContMDiff IT ITB ∞ (fun z : HopfS3 => (⟨z,actualHopfVerticalGenerator z⟩ : TB)) := by
  have hF : ContMDiff (ModelWithCorners.tangent ITR) ITB ∞ (tangentMap ITR IT actualHopfJointRadianOrbit) :=
    actualHopfJointRadianOrbit_contMDiff.contMDiff_tangentMap (by simp)
  have h : tangentMap ITR IT actualHopfJointRadianOrbit ∘ actualHopfOrbitInputJet =
      fun z : HopfS3 => (⟨z,actualHopfVerticalGenerator z⟩ : TB) :=
    funext actualHopfOrbitInputJet_formula
  exact h ▸ hF.comp actualHopfOrbitInputJet_contMDiff

/-- The original, already proved fibrewise horizontal projector, on the
actual native tangent bundle over the same point. -/
def actualHopfHorizontalTangentProjector (p : TB) : TB :=
  ⟨p.1,actualHopfHorizontalProjection p.1 p.2⟩

theorem actualHopfHorizontalTangentProjector_contMDiff :
    ContMDiff ITB ITB ∞ actualHopfHorizontalTangentProjector := by
  intro p
  let e := trivializationAt X3 (TangentSpace IT) p.1
  have hp : ContMDiffAt ITB IT ∞ (fun q : TB => q.1) p :=
    contMDiffAt_proj (TangentSpace IT)
  have hI : ContMDiffAt ITB ITB ∞ (@id TB) p := contMDiffAt_id
  have hX : ContMDiffAt ITB 𝓘(ℝ,X3) ∞ (fun q : TB => (e q).2) p :=
    (contMDiffAt_totalSpace.1 hI).2
  have hW : ContMDiffAt ITB ITB ∞ (fun q : TB => (⟨q.1,actualHopfVerticalGenerator q.1⟩ : TB)) p :=
    actualHopfVerticalSection_contMDiff.contMDiffAt.comp p hp
  have hV : ContMDiffAt ITB 𝓘(ℝ,X3) ∞
      (fun q : TB => (e ⟨q.1,actualHopfVerticalGenerator q.1⟩).2) p :=
    (contMDiffAt_totalSpace.1 hW).2
  have hA := actualHopfConnectionEvaluation_contMDiff.contMDiffAt (x := p)
  have hC : ContMDiffAt ITB 𝓘(ℝ,X3) ∞
      (fun q : TB => (e q).2 -
        actualHopfConnection q.1 q.2 • (e ⟨q.1,actualHopfVerticalGenerator q.1⟩).2) p := by
    have hsub : ContDiff ℝ ∞ (fun x : X3 × X3 => x.1 - x.2) :=
      contDiff_fst.sub contDiff_snd
    exact hsub.contMDiff.contMDiffAt.comp p (hX.prodMk_space (hA.smul hV))
  apply contMDiffAt_totalSpace.2
  refine ⟨hp,?_⟩
  change ContMDiffAt ITB 𝓘(ℝ,X3) ∞ (fun q : TB => (e (actualHopfHorizontalTangentProjector q)).2) p
  apply hC.congr_of_eventuallyEq
  have he : p.1 ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt X3 (TangentSpace IT) p.1
  filter_upwards [hp.continuousAt.preimage_mem_nhds (e.open_baseSet.mem_nhds he)] with q hq
  let L := e.continuousLinearMapAt ℝ q.1
  have hL (u : TangentSpace IT q.1) : (e ⟨q.1,u⟩).2 = L u :=
    (e.continuousLinearMapAt_apply_of_mem ℝ hq u).symm
  change (e ⟨q.1,actualHopfHorizontalProjection q.1 q.2⟩).2 =
    (e ⟨q.1,q.2⟩).2 - actualHopfConnection q.1 q.2 • (e ⟨q.1,actualHopfVerticalGenerator q.1⟩).2
  simp only [hL,actualHopfHorizontalProjection_apply,map_sub,map_smul]

theorem actualHopfHorizontalProjection_range (z : HopfS3) :
    (actualHopfHorizontalProjection z).range = actualHopfHorizontal z := by
  apply le_antisymm
  · rintro v ⟨u,rfl⟩
    exact actualHopfHorizontalProjection_mem z u
  · intro v hv
    have h : actualHopfConnection z v = 0 := hv
    refine ⟨v,?_⟩
    change actualHopfHorizontalProjection z v = v
    rw [actualHopfHorizontalProjection_apply,h,zero_smul,sub_zero]

theorem actualHopfHorizontalProjection_idempotent (z : HopfS3) (v : TangentSpace IT z) :
    actualHopfHorizontalProjection z (actualHopfHorizontalProjection z v) =
      actualHopfHorizontalProjection z v := by
  have h : actualHopfConnection z (actualHopfHorizontalProjection z v) = 0 :=
    actualHopfHorizontalProjection_mem z v
  rw [actualHopfHorizontalProjection_apply z (actualHopfHorizontalProjection z v),
    h,zero_smul,sub_zero]

theorem actualHopfHorizontal_finrank (z : HopfS3) :
    Module.finrank ℝ (actualHopfHorizontal z) = 2 := by
  let L : X3 →ₗ[ℝ] ℝ := (actualHopfConnection z).toLinearMap
  have hs : Surjective L := by
    intro a
    refine ⟨a • actualHopfVerticalGenerator z,?_⟩
    change actualHopfConnection z (a • actualHopfVerticalGenerator z) = a
    rw [map_smul,actualHopfConnection_generator_one,smul_eq_mul,mul_one]
  have h := L.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr hs,finrank_top,Module.finrank_self,Module.finrank_fin_fun] at h
  change Module.finrank ℝ L.ker = 2
  omega

#print axioms actualHopfConnectionEvaluation_contMDiff
#print axioms actualHopfJointRadianOrbit_contMDiff
#print axioms actualHopfVerticalSection_contMDiff
#print axioms actualHopfHorizontalTangentProjector_contMDiff
#print axioms actualHopfHorizontalProjection_range
#print axioms actualHopfHorizontalProjection_idempotent
#print axioms actualHopfHorizontal_finrank
end CannasHarness.Chapter25ActualHopfNativeSmoothHorizontal
