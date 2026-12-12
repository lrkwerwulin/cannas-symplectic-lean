import CannasHarness.Chapter11HoferNativeBishopSameCayleyOriginalSeamCR

/-! Differentiate the actual native boundary equality along the real
seam. The genuine aligned real slice supplies the literal filling
parameter, not just membership of the boundary values in an image. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 16000000
set_option synthInstance.maxHeartbeats 1100000
noncomputable section
open Set Filter Function Manifold
open scoped ContDiff Topology Manifold
namespace CannasHarness.Smooth.Ch11HoferNativeBoundary
open Ch11HoferEnergy Ch11HoferNativeBubble
local notation "P" => CylinderModel
local notation "W" => P×P
local notation "IP" => 𝓘(ℝ,P)
local notation "IR" => 𝓘(ℝ,ℝ)
local notation "IW" => 𝓘(ℝ,W)
variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
local notation "IE" => 𝓘(ℝ,E)
local notation "IC" => ModelWithCorners.prod IR IE

omit [IsManifold IE ∞ M] in
theorem native_hofer_same_real_seam_values_same_native_tangent_jet
    (u v : P→M) {V : Set P} (hV : IsOpen V) (z : P) (hz : z∈V) (hzero : z.1=0)
    (hu : MDifferentiableAt IP IE u z) (hv : MDifferentiableAt IP IE v z)
    (hSame : ∀ y∈V,y.1=0→u y=v y) :
    mfderiv IP IE u z domainT=mfderiv IP IE v z domainT := by
  let e : ℝ→L[ℝ]P := (ContinuousLinearMap.id ℝ ℝ).smulRight domainT
  let γ : ℝ→P := fun t=>z+e t
  have hγ₀ : γ 0=z := by simp [γ]
  have hγ : Continuous γ := continuous_const.add e.continuous
  have h0 : V∈𝓝 (γ 0) := by rw [hγ₀]; exact hV.mem_nhds hz
  have hN : ∀ᶠ t in 𝓝 (0:ℝ),γ t∈V := hγ.continuousAt.tendsto.eventually h0
  have hReal (t : ℝ) : (γ t).1=0 := by
    change (z+e t).1=0
    unfold e
    rw [ContinuousLinearMap.smulRight_apply,ContinuousLinearMap.id_apply]
    change z.1+t*(0:ℝ)=0
    rw [mul_zero,add_zero,hzero]
  have hEq : u∘γ =ᶠ[𝓝 (0:ℝ)] v∘γ := hN.mono (fun t ht=>hSame (γ t) ht (hReal t))
  have hdγ : HasFDerivAt γ e (0:ℝ) := e.hasFDerivAt.const_add z
  have hdu : HasMFDerivAt IP IE u (γ 0) (mfderiv IP IE u z) := hγ₀.symm ▸ hu.hasMFDerivAt
  have hdv : HasMFDerivAt IP IE v (γ 0) (mfderiv IP IE v z) := hγ₀.symm ▸ hv.hasMFDerivAt
  have hU := (hdu.comp 0 hdγ.hasMFDerivAt).mfderiv
  have hV' := (hdv.comp 0 hdγ.hasMFDerivAt).mfderiv
  have he : (mfderiv IP IE u z).comp e=(mfderiv IP IE v z).comp e :=
    hU.symm.trans ((hEq.mfderiv_eq (I:=IR) (I':=IE)).trans hV')
  have h := congrArg (fun A : ℝ→L[ℝ]E=>A 1) he
  change mfderiv IP IE u z (e 1)=mfderiv IP IE v z (e 1) at h
  have hOne : e 1=domainT := by simp [e]
  simpa only [hOne] using h

omit [IsManifold IE ∞ M] in
theorem actual_native_hofer_aligned_real_seam_tangent_is_actual_filling_derivative
    (Q : OpenPartialHomeomorph W (ℝ×M)) (hQ : ContMDiffOn IW IC ∞ Q Q.source)
    (ι : P→M) (height : ℝ) (p : P) {V₀ : Set P} (hV₀ : IsOpen V₀) (hι : ContMDiffOn IP IE ∞ ι V₀)
    (hSlice : ∀ s : P,(s,0)∈Q.source→p+s∈V₀ ∧ Q (s,0)=(height,ι (p+s)))
    (g : P→W) {V : Set P} (hV : IsOpen V) (hg : ContDiffOn ℝ 1 g V) (hG : MapsTo g V Q.source)
    (hReal : ∀ w∈V,w.1=0→(g w).2=0)
    (z : P) (hz : z∈V) (hzero : z.1=0) :
    let u := fun w=>(Q (g w)).2
    let k := fun w=>p+(g w).1
    k z∈V₀ ∧ Q (g z)=(height,ι (k z)) ∧
    mfderiv IP IE u z domainT=mfderiv IP IE ι (k z) (fderiv ℝ k z domainT) ∧
    mfderiv IP IE u z domainT∈(nativeCharacteristicDiskDerivative (E:=E) ι (k z)).toLinearMap.range := by
  let u := fun w=>(Q (g w)).2
  let k := fun w=>p+(g w).1
  have hPoint (w : P) (hw : w∈V) (hw₀ : w.1=0) : k w∈V₀ ∧ Q (g w)=(height,ι (k w)) := by
    have hG' : ((g w).1,0)∈Q.source := by
      have h : ((g w).1,0)=g w := Prod.ext rfl (hReal w hw hw₀).symm
      rw [h]; exact hG hw
    have hE : ((g w).1,0)=g w := Prod.ext rfl (hReal w hw hw₀).symm
    exact ⟨(hSlice (g w).1 hG').1,(congrArg (Q : W→ℝ×M) hE).symm.trans (hSlice (g w).1 hG').2⟩
  have huC : ContMDiffOn IP IE 1 u V :=
    contMDiff_snd.comp_contMDiffOn ((hQ.of_le (by simp)).comp hg.contMDiffOn hG)
  have hu := ((huC z hz).contMDiffAt (hV.mem_nhds hz)).mdifferentiableAt one_ne_zero
  have hgD := ((hg z hz).contDiffAt (hV.mem_nhds hz)).differentiableAt one_ne_zero
  have hkD : DifferentiableAt ℝ k z := (((ContinuousLinearMap.fst ℝ P P).differentiableAt).comp z hgD).const_add p
  have hiD := ((hι (k z) (hPoint z hz hzero).1).contMDiffAt (hV₀.mem_nhds (hPoint z hz hzero).1)).mdifferentiableAt (by simp)
  have hEq := native_hofer_same_real_seam_values_same_native_tangent_jet u (ι∘k) hV z hz hzero hu
    (hiD.comp z hkD.mdifferentiableAt) (fun w hw hw₀=>congrArg Prod.snd (hPoint w hw hw₀).2)
  have hD := (hiD.hasMFDerivAt.comp z hkD.hasFDerivAt.hasMFDerivAt).mfderiv
  have hJ : mfderiv IP IE u z domainT=mfderiv IP IE ι (k z) (fderiv ℝ k z domainT) :=
    hEq.trans (congrArg (fun D : P→L[ℝ]E=>D domainT) hD)
  exact ⟨(hPoint z hz hzero).1,(hPoint z hz hzero).2,hJ,⟨fderiv ℝ k z domainT,hJ.symm⟩⟩

#print axioms native_hofer_same_real_seam_values_same_native_tangent_jet
#print axioms actual_native_hofer_aligned_real_seam_tangent_is_actual_filling_derivative
end CannasHarness.Smooth.Ch11HoferNativeBoundary
