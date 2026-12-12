import CannasHarness.Chapter24ActualHW18AxialSphereRotation
import CannasHarness.Chapter20ActualHW15DualCotangentSign
import Mathlib.Geometry.Manifold.VectorBundle.Hom
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv

/-! On the actual smooth cotangent bundle of the round sphere, the printed
angular momentum is evaluation on the genuine axial infinitesimal
rotation. Its actual derivative is onto at all nonzero levels by the
vertical scaling derivative, using the exact finite-dimensional
cotangent pairing rule already checked for HW15 (7). -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped Manifold ContDiff Topology
open Bundle Function
namespace CannasHarness.Smooth.Ch24HW18

local instance cotangentSphereFinrank : Fact (Module.finrank ℝ Ambient = 2 + 1) := ⟨by simp⟩

local notation "I" => 𝓡 2
local notation "JR" => 𝓘(ℝ,ℝ)
abbrev DualModel := Model →L[ℝ] ℝ
abbrev SphereCotangentFiber (q : Sphere) :=
  TangentSpace I q →L[ℝ] Bundle.Trivial Sphere ℝ q
abbrev Phase := Bundle.TotalSpace DualModel SphereCotangentFiber
abbrev PhaseI := (I).prod 𝓘(ℝ,DualModel)

theorem actualPhaseIsManifold : IsManifold PhaseI ∞ Phase :=
  Bundle.TotalSpace.isManifold (IB := I) (F := DualModel) (E := SphereCotangentFiber)

def nativeAxialVelocity (q : Sphere) : TangentSpace I q :=
  mfderiv JR I (sphereRealOrbit q) 0 (1 : ℝ)

def nativeAxialSection (q : Sphere) : TangentBundle I Sphere :=
  Bundle.TotalSpace.mk' Model q (nativeAxialVelocity q)

theorem nativeAxialSection_smooth : ContMDiff I (I).tangent ∞ nativeAxialSection := by
  let c : TangentBundle JR ℝ := Bundle.TotalSpace.mk' ℝ (0 : ℝ) (1 : ℝ)
  let z : Sphere → TangentBundle I Sphere := Bundle.zeroSection Model (TangentSpace I)
  let E := equivTangentBundleProd JR ℝ I Sphere
  let P : Sphere → TangentBundle ((JR).prod I) (ℝ × Sphere) := fun q => E.symm (c,z q)
  let F : ℝ × Sphere → Sphere := fun p => sphereRealOrbit p.2 p.1
  have hz : ContMDiff I (I).tangent ∞ z := Bundle.contMDiff_zeroSection ℝ _
  have hP : ContMDiff I ((JR).prod I).tangent ∞ P :=
    contMDiff_equivTangentBundleProd_symm.comp (contMDiff_const.prodMk hz)
  have hF : ContMDiff ((JR).prod I) I ∞ F := sphereRealOrbit_joint_smooth
  have hTF : ContMDiff ((JR).prod I).tangent (I).tangent ∞ (tangentMap ((JR).prod I) I F) :=
    hF.contMDiff_tangentMap (by simp)
  have he : tangentMap ((JR).prod I) I F ∘ P = nativeAxialSection := by
    funext q
    let ι : ℝ → ℝ × Sphere := fun t => (t,q)
    have hI : ContMDiff JR ((JR).prod I) ∞ ι := contMDiff_id.prodMk contMDiff_const
    have hi : MDifferentiableAt JR ((JR).prod I) ι (0 : ℝ) :=
      hI.contMDiffAt.mdifferentiableAt (by simp)
    have hi' : mfderiv JR ((JR).prod I) ι (0 : ℝ) =
        (ContinuousLinearMap.id ℝ ℝ).prod (0 : ℝ →L[ℝ] Model) := by
      have hid : MDifferentiableAt JR JR (id : ℝ → ℝ) (0 : ℝ) := mdifferentiableAt_id
      have hc : MDifferentiableAt JR I (fun _ : ℝ => q) (0 : ℝ) := mdifferentiableAt_const
      have h := mfderiv_prodMk hid hc
      rw [mfderiv_id,mfderiv_const] at h
      exact h
    have h := mfderiv_comp (0 : ℝ) (hF.contMDiffAt.mdifferentiableAt (by simp)) hi
    rw [hi'] at h
    have hV := congrArg (fun L : ℝ →L[ℝ] Model => L 1) h
    refine Bundle.TotalSpace.ext (sphereRealOrbit_zero q) ?_
    exact heq_of_eq hV.symm
  rw [← he]
  exact hTF.comp hP

theorem actualPhaseProjection_smooth : ContMDiff PhaseI I ∞ (fun p : Phase => p.proj) :=
  Bundle.contMDiff_proj SphereCotangentFiber

/-- This is the original globally defined J, with no coordinate singularity
and with the positive angle normalization. -/
def nativeAngularMomentum (p : Phase) : ℝ :=
  p.snd (nativeAxialVelocity p.proj)

theorem nativeAngularMomentum_smooth : ContMDiff PhaseI JR ∞ nativeAngularMomentum := by
  have hV : ContMDiff PhaseI (I).tangent ∞ (fun p : Phase => nativeAxialSection p.proj) :=
    nativeAxialSection_smooth.comp actualPhaseProjection_smooth
  have h : ContMDiff PhaseI ((I).prod JR) ∞
      (fun p : Phase => Bundle.TotalSpace.mk' ℝ (E := Bundle.Trivial Sphere ℝ) p.proj (nativeAngularMomentum p)) :=
    ContMDiff.clm_bundle_apply (E₁ := TangentSpace I) (E₂ := Bundle.Trivial Sphere ℝ)
      (b := fun p : Phase => p.proj) (v := fun p => nativeAxialVelocity p.proj)
      (ϕ := fun p => p.snd) contMDiff_id hV
  intro p
  exact ((contMDiffAt_totalSpace (IB := I)).mp (h.contMDiffAt (x := p))).2

def phaseScaleCurve (p : Phase) (t : ℝ) : Phase :=
  Bundle.TotalSpace.mk' DualModel p.proj ((1+t) • p.snd)

@[simp] theorem phaseScaleCurve_zero (p : Phase) : phaseScaleCurve p 0 = p := by
  cases p
  simp [phaseScaleCurve]

theorem phaseScaleCurve_smooth (p : Phase) : ContMDiff JR PhaseI ∞ (phaseScaleCurve p) := by
  intro t
  let e := trivializationAt DualModel SphereCotangentFiber p.proj
  have hp : p.proj ∈ e.baseSet := mem_baseSet_trivializationAt DualModel SphereCotangentFiber p.proj
  have hs : (fun s => (e (phaseScaleCurve p s)).2) = fun s => (1+s) • (e p).2 := by
    funext s
    change (e ⟨p.proj,(1+s) • p.snd⟩).2 = (1+s) • (e ⟨p.proj,p.snd⟩).2
    let L := e.continuousLinearMapAt ℝ p.proj
    have hh (a : SphereCotangentFiber p.proj) : L a = (e ⟨p.proj,a⟩).2 :=
      Bundle.Trivialization.continuousLinearMapAt_apply_of_mem ℝ e hp a
    rw [← hh,← hh,L.map_smul]
  apply (contMDiffAt_totalSpace (IB := I)).2
  refine ⟨contMDiffAt_const,?_⟩
  change ContMDiffAt JR 𝓘(ℝ,DualModel) ∞ (fun s => (e (phaseScaleCurve p s)).2) t
  rw [hs]
  exact ((contDiff_const.add contDiff_id).smul contDiff_const).contMDiff.contMDiffAt

/-- Along the actual vertical ray, the derivative is J(p). The calculation
uses the same literal covector evaluation derivative as accepted HW15 (7). -/
theorem nativeAngularMomentum_vertical_derivative (p : Phase) :
    HasDerivAt (nativeAngularMomentum ∘ phaseScaleCurve p) (nativeAngularMomentum p) 0 := by
  open CannasHarness.Legendre.Ch20 in
  let Z : Model := nativeAxialVelocity p.proj
  let α : DualModel := p.snd
  let D : ℝ → Model × DualModel := fun t => (Z,(1+t) • α)
  have hS : HasDerivAt (fun t : ℝ => (1+t) • α) α 0 := by
    simpa only [one_smul, id_eq] using ((hasDerivAt_id (0 : ℝ)).const_add 1).smul_const α
  have hD : HasDerivAt D (0,α) 0 := (hasDerivAt_const 0 Z).prodMk hS
  have hC : ContDiff ℝ ∞ (hw15Pairing Model) := contDiff_snd.clm_apply contDiff_fst
  have h := (hC.contDiffAt (x := D 0)).differentiableAt (by simp)
  have h := h.hasFDerivAt.comp_hasDerivAt 0 hD
  rw [hw15Pairing_fderiv] at h
  have he : (hw15FirstTautologicalLinear Model (D 0) +
      hw15SecondTautologicalLinear Model (D 0)) (0,α) = nativeAngularMomentum p := by
    change ((1+(0:ℝ)) • α) 0 + α Z = α Z
    simp
  rwa [he] at h

theorem nativeAngularMomentum_derivative_surjective_of_ne_zero (p : Phase)
    (hp : nativeAngularMomentum p ≠ 0) :
    Function.Surjective (show Model × DualModel →L[ℝ] ℝ from
      mfderiv PhaseI JR nativeAngularMomentum p) := by
  let d : Model × DualModel →L[ℝ] ℝ := mfderiv PhaseI JR nativeAngularMomentum p
  let D : ℝ →L[ℝ] (Model × DualModel) := mfderiv JR PhaseI (phaseScaleCurve p) 0
  let v : Model × DualModel := D 1
  have hJ : MDifferentiableAt PhaseI JR nativeAngularMomentum p :=
    nativeAngularMomentum_smooth.contMDiffAt.mdifferentiableAt (by simp)
  have hS : MDifferentiableAt JR PhaseI (phaseScaleCurve p) 0 :=
    (phaseScaleCurve_smooth p).contMDiffAt.mdifferentiableAt (by simp)
  have h0 : phaseScaleCurve p 0 = p := phaseScaleCurve_zero p
  have hh : fderiv ℝ (nativeAngularMomentum ∘ phaseScaleCurve p) 0 = d.comp D := by
    have h := mfderiv_comp_of_eq hJ hS h0
    rw [mfderiv_eq_fderiv,h0] at h
    exact h
  have hv := congrArg (fun L : ℝ →L[ℝ] ℝ => L 1) hh
  rw [(nativeAngularMomentum_vertical_derivative p).hasFDerivAt.fderiv] at hv
  have hdv : d v = nativeAngularMomentum p := by
    simpa only [ContinuousLinearMap.toSpanSingleton_apply,one_smul,ContinuousLinearMap.comp_apply] using hv.symm
  intro a
  refine ⟨(a / nativeAngularMomentum p) • v,?_⟩
  change d ((a / nativeAngularMomentum p) • v) = a
  rw [d.map_smul,hdv,smul_eq_mul,div_mul_cancel₀ a hp]

#print axioms nativeAxialSection_smooth
#print axioms nativeAngularMomentum_smooth
#print axioms phaseScaleCurve_smooth
#print axioms nativeAngularMomentum_vertical_derivative
#print axioms nativeAngularMomentum_derivative_surjective_of_ne_zero
end CannasHarness.Smooth.Ch24HW18
