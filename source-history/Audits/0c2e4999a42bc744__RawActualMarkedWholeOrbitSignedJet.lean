import CannasHarness.Chapter28ActualMarkedWholeOrbitSignedJet
set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 8300000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Function Module
open LinearMap (BilinForm)
open scoped Manifold ContDiff
namespace RawActualMarkedWholeOrbitSignedJet
open CannasHarness.Smooth
open CannasHarness.Chapter28ActualMarkedWholeOrbitSignedJet
open CannasHarness.Chapter28ActualMarkedHamiltonianTubeSelection
open CannasHarness.Chapter28ActualStockPeriodExponentialJet
open CannasHarness.Chapter28CompactFixedTangentAverage
open CannasHarness.Chapter29StandardCircleProductManifold

abbrev L := Unit→Circle
abbrev D := CircleProductModel Unit
local notation "Iᴸ" => 𝓘(ℝ,D)
local notation "Iᶜ" => 𝓘(ℝ,ℂ)
local instance stockCharts : ChartedSpace D L := standardCircleProductChartedSpace Unit
local instance stockLie : LieGroup Iᴸ ∞ L := standardCircleProductLieGroup Unit

def rawArea : BilinForm ℝ ℂ where
  toFun u := u.re • Complex.imCLM.toLinearMap-u.im • Complex.reCLM.toLinearMap
  map_add' u v := by
    ext w
    simp only [LinearMap.sub_apply,LinearMap.smul_apply,ContinuousLinearMap.coe_coe,
      Complex.reCLM_apply,Complex.imCLM_apply,Complex.add_re,Complex.add_im,LinearMap.add_apply,smul_eq_mul]
    ring
  map_smul' t u := by
    ext w
    simp only [LinearMap.sub_apply,LinearMap.smul_apply,ContinuousLinearMap.coe_coe,
      Complex.reCLM_apply,Complex.imCLM_apply,Complex.smul_re,Complex.smul_im,smul_eq_mul, RingHom.id_apply]
    ring

theorem rawArea_value (u v : ℂ) : rawArea u v=u.re*v.im-u.im*v.re := rfl

theorem rawArea_nd : rawArea.Nondegenerate := by
  constructor
  · intro x hx
    have hI := hx Complex.I
    have h1 := hx 1
    apply Complex.ext
    · simpa [rawArea_value] using hI
    · simpa [rawArea_value] using h1
  · intro x hx
    have hI := hx Complex.I
    have h1 := hx 1
    apply Complex.ext
    · simpa [rawArea_value] using hI
    · simpa [rawArea_value] using h1

def rawHAction : SmoothAction D L ℂ ℂ where
  action _ x := x
  one _ := rfl
  mul _ _ _ := rfl
  smooth := contMDiff_snd

theorem rawH_fixed (g : L) : rawHAction.action g (1:ℂ)=(1:ℂ) := rfl

def rawCoeff (g : L) : ℂ := g ()
theorem rawCoeff_smooth : ContMDiff Iᴸ Iᶜ ∞ rawCoeff :=
  (contDiff_apply ℝ ℂ ()).contMDiff.comp (standardCircleProduct_complex_coe_contMDiff Unit)

def rawLAction : SmoothAction D L ℂ ℂ where
  action g x := rawCoeff g*x
  one x := by simp [rawCoeff]
  mul g h x := by
    change rawCoeff (g*h)*x=rawCoeff g*(rawCoeff h*x)
    simp [rawCoeff,mul_assoc]
  smooth := by
    have h : ContDiff ℝ ∞ (fun z : ℂ × ℂ↦z.1*z.2) := contDiff_fst.mul contDiff_snd
    exact h.contMDiff.comp ((rawCoeff_smooth.comp contMDiff_fst).prodMk_space contMDiff_snd)

theorem rawOrbit_injective : Injective (fun g : L↦rawLAction.action g (1:ℂ)) := by
  intro g h he
  have hh : rawCoeff g*1=rawCoeff h*1 := he
  rw [mul_one,mul_one] at hh
  funext k
  cases k
  exact Subtype.ext hh

local notation "J" => (actualMarkedOrbitJet (D:=D) (E:=ℂ) (L:=L) (M:=ℂ) rawLAction (1:ℂ))

/-- At the actual nonzero original orbit the native derivative is
purely imaginary. Use the literal period-one exponential surjection,
not a fictitious derivative of a missing group chart. -/
theorem rawOrbit_native_Re_zero (v : D) : ((J) v).re=0 := by
  obtain ⟨r,hr⟩ := (actualStockPeriodExponentialJet_bijective (K:=Unit)).2 v
  let pι : L→Unit→ℂ := fun g k↦(g k : ℂ)
  let Q : D→L[ℝ](Unit→ℂ) := mfderiv Iᴸ 𝓘(ℝ,Unit→ℂ) pι (1:L)
  let A : (Unit→ℂ)→L[ℝ]ℂ := ContinuousLinearMap.proj ()
  have hg : (fun g : L↦rawLAction.action g (1:ℂ))=A ∘ pι := funext fun g↦mul_one (rawCoeff g)
  let d (f : L→ℂ) : D→L[ℝ]ℂ := mfderiv Iᴸ Iᶜ f (1:L)
  have hd := mfderiv_comp (1:L) ((A.hasFDerivAt (x:=pι 1)).hasMFDerivAt.mdifferentiableAt)
    ((standardCircleProduct_complex_coe_contMDiff Unit).mdifferentiableAt (x:=(1:L)) (by simp))
  have he : (J)=A.comp Q := by
    have hp : (mfderiv 𝓘(ℝ,Unit→ℂ) Iᶜ A (pι 1) : (Unit→ℂ)→L[ℝ]ℂ)=A :=
      A.hasFDerivAt.hasMFDerivAt.mfderiv
    change d (A ∘ pι)=(mfderiv 𝓘(ℝ,Unit→ℂ) Iᶜ A (pι 1) : (Unit→ℂ)→L[ℝ]ℂ).comp Q at hd
    exact (congrArg d hg).trans (hd.trans (congrArg (fun b : (Unit→ℂ)→L[ℝ]ℂ↦b.comp Q) hp))
  have hc := congrFun (actualStockPeriodExponentialJet_complex r) ()
  have hq : (Q v) ()=(((2*Real.pi*r () : ℝ):ℂ)*Complex.I) :=
    (congrArg (fun u : D↦Q u ()) hr).symm.trans hc
  have hf : (J) v=(Q v) () := congrArg (fun f : D→L[ℝ]ℂ↦f v) he
  rw [hf,hq]
  simp

def rawMoment (v : D)(z : ℂ) : ℝ := (-((J) v).im/2)*(z.re*z.re+z.im*z.im)

theorem rawMoment_smooth (v : D) : ContMDiff Iᶜ 𝓘(ℝ,ℝ) ∞ (rawMoment v) := by
  apply ContDiff.contMDiff
  have h : ContDiff ℝ ∞ (fun z : ℂ↦z.re*z.re+z.im*z.im) :=
    (Complex.reCLM.contDiff.mul Complex.reCLM.contDiff).add
      (Complex.imCLM.contDiff.mul Complex.imCLM.contDiff)
  exact contDiff_const.mul h

theorem rawMoment_invariant (v : D)(l : L) :
    rawMoment v (rawLAction.action l (1:ℂ))=rawMoment v 1 := by
  change (-((J) v).im/2)*((rawCoeff l*1).re*(rawCoeff l*1).re+(rawCoeff l*1).im*(rawCoeff l*1).im)=_
  rw [mul_one,←Complex.normSq_apply,show Complex.normSq (rawCoeff l)=1 from Circle.normSq_coe (l ())]
  simp [rawMoment]

/-- Original signed derivative at radius one, not just the form at the
fixed origin. Calibration uses the actual original orbit generator. -/
theorem rawMoment_hamiltonian_at_one (v : D)(w : ℂ) :
    (mfderiv Iᶜ 𝓘(ℝ,ℝ) (rawMoment v) (1:ℂ) : ℂ→L[ℝ]ℝ) w=rawArea ((J) v) w := by
  let T : ℂ→L[ℝ]ℝ := (-((J) v).im/2) •
    (((1:ℂ).re•Complex.reCLM+(1:ℂ).re•Complex.reCLM)+
      ((1:ℂ).im•Complex.imCLM+(1:ℂ).im•Complex.imCLM))
  have h1 := Complex.reCLM.hasFDerivAt (x:=(1:ℂ))
  have h2 := Complex.imCLM.hasFDerivAt (x:=(1:ℂ))
  have hh : HasFDerivAt (rawMoment v) T (1:ℂ) :=
    ((h1.mul h1).add (h2.mul h2)).const_mul (-((J) v).im/2)
  have hd : (mfderiv Iᶜ 𝓘(ℝ,ℝ) (rawMoment v) (1:ℂ) : ℂ→L[ℝ]ℝ)=T :=
    hh.hasMFDerivAt.mfderiv
  calc
    _=T w := congrArg (fun f : ℂ→L[ℝ]ℝ↦f w) hd
    _=_ := by
      simp [T,rawArea_value,rawOrbit_native_Re_zero,smul_eq_mul]
      ring

theorem rawL_preserves_area (g : L)(z u v : ℂ) :
    let D₁ : ℂ→L[ℝ]ℂ := mfderiv Iᶜ Iᶜ (rawLAction.action g) z
    rawArea (D₁ u) (D₁ v)=rawArea u v := by
  let CL : ℂ→L[ℝ]ℂ := (ContinuousLinearMap.mul ℝ ℂ) (rawCoeff g)
  have hEq : (mfderiv Iᶜ Iᶜ (rawLAction.action g) z : ℂ→L[ℝ]ℂ)=CL :=
    CL.hasFDerivAt.hasMFDerivAt.mfderiv
  change rawArea ((mfderiv Iᶜ Iᶜ (rawLAction.action g) z : ℂ→L[ℝ]ℂ) u)
    ((mfderiv Iᶜ Iᶜ (rawLAction.action g) z : ℂ→L[ℝ]ℂ) v)=rawArea u v
  rw [hEq]
  change rawArea (rawCoeff g*u) (rawCoeff g*v)=rawArea u v
  calc
    _=Complex.normSq (rawCoeff g)*rawArea u v := by
      simp only [rawArea_value,Complex.normSq_apply,Complex.mul_re,Complex.mul_im]
      ring
    _=_ := by
      have h : Complex.normSq (rawCoeff g)=1 := Circle.normSq_coe (g ())
      rw [h,one_mul]

/-- Raw actual plane: the nontrivial complement circle rotates ℂ;
the original radius-one orbit is genuinely nonzero. The entire
arbitrary-rank construction is instantiated without any tube,
invariant decomposition or native producer being supplied. -/
theorem raw_rotating_plane_actual_whole_orbit :
    ∃ (W T : Submodule ℝ ℂ)(hT : IsCompl T (rawArea.orthogonal (J).toLinearMap.range))
      (hD : Disjoint T W)(hJ : Injective (J)),
      ActualMarkedWholeOrbitSignedTube rawHAction rawLAction (1:ℂ) rawH_fixed
        (fun _↦rawArea) rawArea_nd W T hT hD hJ := by
  have ha : rawArea.IsAlt := fun x↦by rw [rawArea_value]; ring
  have hB (g : L)(u v : ℂ) : rawArea (fixedTangentRepresentation rawHAction (1:ℂ) rawH_fixed g u)
      (fixedTangentRepresentation rawHAction (1:ℂ) rawH_fixed g v)=rawArea u v := by
    have e : (mfderiv Iᶜ Iᶜ (rawHAction.action g) (1:ℂ) : ℂ→L[ℝ]ℂ)=
        ContinuousLinearMap.id ℝ ℂ := mfderiv_id
    change rawArea ((mfderiv Iᶜ Iᶜ (rawHAction.action g) (1:ℂ) : ℂ→L[ℝ]ℂ) u)
      ((mfderiv Iᶜ Iᶜ (rawHAction.action g) (1:ℂ) : ℂ→L[ℝ]ℂ) v)=rawArea u v
    rw [e]
    rfl
  obtain ⟨W,T,hT,hD,hJ,_hUW,_hND,_hW,_hFix,hTube⟩ :=
    exists_actualMarkedOriginalWholeOrbitSignedTube rawHAction rawLAction (1:ℂ) rawH_fixed
      (fun _↦rawArea) rawArea_nd ha (fun _ _ _↦rfl) rawOrbit_injective hB
      rawMoment rawMoment_smooth rawMoment_invariant rawMoment_hamiltonian_at_one rawL_preserves_area
  exact ⟨W,T,hT,hD,hJ,hTube⟩

end RawActualMarkedWholeOrbitSignedJet

#print axioms CannasHarness.Chapter28ActualNormedSymplecticSlice.exists_actualNormedCompactSymplecticSlice
#print axioms CannasHarness.Chapter28ActualNormedSymplecticSlice.actualMarkedSymplecticSlice_isCompl
#print axioms CannasHarness.Chapter28ActualMarkedSymplecticFiber.actualMarkedCotangentEquiv_apply
#print axioms CannasHarness.Chapter28ActualMarkedSymplecticFiber.actualMarkedCotangentEquiv_eq_transverseMomentum
#print axioms CannasHarness.Chapter28ActualMarkedSymplecticFiber.actualMarkedFiber_signed_pairing
#print axioms CannasHarness.Chapter28ActualTubeWholeOrbitDifferential.actualTubeDifferential_center
#print axioms CannasHarness.Chapter28ActualTubeWholeOrbitDifferential.actualTubeLeftJetEquiv_value
#print axioms CannasHarness.Chapter28ActualTubeWholeOrbitDifferential.actualTubeDifferential_covariant
#print axioms CannasHarness.Chapter28ActualMarkedHamiltonianTubeSelection.actualMarkedOrbitRange_isotropic
#print axioms CannasHarness.Chapter28ActualMarkedHamiltonianTubeSelection.exists_actualMarkedOriginalHamiltonianTube
#print axioms CannasHarness.Chapter28ActualMarkedWholeOrbitSignedJet.actualMarkedWholeOrbitSignedTube_of_tube
#print axioms CannasHarness.Chapter28ActualMarkedWholeOrbitSignedJet.exists_actualMarkedOriginalWholeOrbitSignedTube
#print axioms RawActualMarkedWholeOrbitSignedJet.rawMoment_hamiltonian_at_one
#print axioms RawActualMarkedWholeOrbitSignedJet.raw_rotating_plane_actual_whole_orbit
