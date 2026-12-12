import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Topology.Algebra.Module.FiniteDimension

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 9000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Function Filter Topology
namespace CannasHarness.Chapter28ActualResidualFiberIFT

variable {Z B:Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z]
  [NormedAddCommGroup B] [NormedSpace ℝ B] [FiniteDimensional ℝ B]

/-- Construct a genuine coordinate differential: its first coordinate
is the orbit projection, and its second is induced by the actual
residual derivative, using a left inverse only on the transverse
range. This does not assume that the residual map is surjective
into its ambient target. -/
theorem residualDerivative_split
    (U:Submodule ℝ Z) (L:Z→L[ℝ]B) (hL:L.toLinearMap.ker=U) :
    ∃(Y:Submodule ℝ Z)(C:Z≃L[ℝ](U×Y))(q:B→L[ℝ]Y),
      (∀u:U,C u=(u,0)) ∧ ∀z:Z,q (L z)=(C z).2 := by
  obtain ⟨Y,hY⟩ := Submodule.exists_isCompl U
  let l : Y→ₗ[ℝ]B := L.toLinearMap.comp Y.subtype
  have hl : l.ker=⊥ := by
    apply le_antisymm _ bot_le
    intro y hy
    have hyU : (y:Z)∈U := by
      rw [←hL]
      exact hy
    have hy0 : (y:Z)=0 :=
      (Submodule.disjoint_def.mp hY.disjoint _ hyU y.property)
    exact (Submodule.mem_bot ℝ).2 (Subtype.ext hy0)
  obtain ⟨l₁,hl₁⟩ := l.exists_leftInverse_of_injective hl
  let C := (U.prodEquivOfIsCompl Y hY).symm.toContinuousLinearEquiv
  let q : B→L[ℝ]Y := l₁.toContinuousLinearMap
  have hCL (u:U) : C u=(u,0) := Submodule.prodEquivOfIsCompl_symm_apply_left U Y hY u
  refine ⟨Y,C,q,hCL,?_⟩
  intro z
  have hZ : ((C z).1:Z)+((C z).2:Z)=z := by
    have h := (U.prodEquivOfIsCompl Y hY).apply_symm_apply z
    rw [Submodule.coe_prodEquivOfIsCompl'] at h
    exact h
  have h₀ : L ((C z).1:Z)=0 := by
    have h : ((C z).1:Z)∈L.toLinearMap.ker := hL.symm ▸ (C z).1.property
    exact h
  have h₁ : q (L ((C z).2:Z))=(C z).2 := by
    have h := LinearMap.congr_fun hl₁ (C z).2
    exact h
  calc
    q (L z)=q (L (((C z).1:Z)+((C z).2:Z))) := congrArg (fun y:Z↦q (L y)) hZ.symm
    _=(C z).2 := by rw [map_add,h₀,zero_add,h₁]

/-- The actual local center fiber is captured by the actual orbit
parameter as soon as its first jet is the embedding of the kernel
of the residual derivative and the orbit keeps the nonlinear value
constant. This constructs both local inverses; no supplied
fiber chart, residual surjection, or rank theorem is required. -/
theorem exists_localFiber_in_orbit_of_exact_jets
    (U:Submodule ℝ Z) (f:Z→B) (o:U→Z) (L:Z→L[ℝ]B)
    (hf:ContDiffAt ℝ 1 f 0) (ho:ContDiffAt ℝ 1 o 0)
    (hDf:HasFDerivAt f L 0) (hDo:HasFDerivAt o U.subtypeL 0)
    (hL:L.toLinearMap.ker=U) (h0:o 0=0)
    (hConst:∀ᶠ u in 𝓝 (0:U),f (o u)=f 0) (H:Set U) (hH:H∈𝓝 (0:U)) :
    ∃V:Set Z,IsOpen V ∧ (0:Z)∈V ∧ ∀x∈V,f x=f 0→∃u∈H,o u=x := by
  obtain ⟨Y,C,q,hCU,hC⟩ := residualDerivative_split U L hL
  let π : Z→L[ℝ]U := (ContinuousLinearMap.fst ℝ U Y).comp C.toContinuousLinearMap
  let F : Z→U×Y := fun z↦(π z,q (f z-f 0))
  have hF : ContDiffAt ℝ 1 F 0 :=
    π.contDiff.contDiffAt.prodMk (q.contDiff.contDiffAt.comp 0 (hf.sub contDiffAt_const))
  have hDF : HasFDerivAt F C.toContinuousLinearMap 0 := by
    have h := π.hasFDerivAt.prodMk (q.hasFDerivAt.comp 0 (hDf.sub_const (f 0)))
    have he : π.prod (q.comp L)=C.toContinuousLinearMap := by
      apply ContinuousLinearMap.ext
      intro x
      exact Prod.ext rfl (hC x)
    rwa [he] at h
  letI : CompleteSpace Z := FiniteDimensional.complete ℝ Z
  letI : CompleteSpace U := FiniteDimensional.complete ℝ U
  let e := hF.toOpenPartialHomeomorph F hDF (by simp)
  have he0 : (0:Z)∈e.source := hF.mem_toOpenPartialHomeomorph_source hDF _
  have he : (e:Z→U×Y)=F := hF.toOpenPartialHomeomorph_coe hDF _
  let a : U→U := π ∘ o
  have ha : ContDiffAt ℝ 1 a 0 := π.contDiff.contDiffAt.comp 0 ho
  have hDa : HasFDerivAt a (ContinuousLinearEquiv.refl ℝ U).toContinuousLinearMap 0 := by
    have hd := π.hasFDerivAt.comp 0 hDo
    have he' : π.comp U.subtypeL=(ContinuousLinearEquiv.refl ℝ U).toContinuousLinearMap := by
      apply ContinuousLinearMap.ext
      intro u
      change (C (u:Z)).1=u
      rw [hCU]
    rwa [he'] at hd
  have ha0 : a 0=0 := by simp [a,h0]
  let k := ha.toOpenPartialHomeomorph a hDa (by simp)
  have hk0 : (0:U)∈k.source := ha.mem_toOpenPartialHomeomorph_source hDa _
  have hk : (k:U→U)=a := ha.toOpenPartialHomeomorph_coe hDa _
  have hkT : (0:U)∈k.target := by simpa [hk,ha0] using k.map_source hk0
  have hki0 : k.symm 0=0 := by
    have heq : k 0=0 := congrFun hk 0 |>.trans ha0
    exact (congrArg k.symm heq.symm).trans (k.left_inv hk0)
  have hcont : ContinuousAt (k.symm:U→U) (0:U) :=
    (k.continuousOn_symm 0 hkT).continuousAt (k.open_target.mem_nhds hkT)
  let u : Z→U := k.symm ∘ π
  have hu0 : u 0=0 := by simpa [u] using hki0
  have hu : ContinuousAt u 0 := by
    have h : ContinuousAt (k.symm:U→U) (π 0) := (map_zero π).symm ▸ hcont
    exact h.comp π.continuous.continuousAt
  have huT : ∀ᶠ z in 𝓝 (0:Z),π z∈k.target :=
    π.continuous.continuousAt (by simpa only [map_zero] using k.open_target.mem_nhds hkT)
  have huH : ∀ᶠ z in 𝓝 (0:Z),u z∈H :=
    hu (by simpa only [hu0] using hH)
  have huN : Tendsto u (𝓝 (0:Z)) (𝓝 (0:U)) := by
    have h : Tendsto u (𝓝 (0:Z)) (𝓝 (u 0)) := hu
    rwa [hu0] at h
  have huC : ∀ᶠ z in 𝓝 (0:Z),f (o (u z))=f 0 := huN.eventually hConst
  have huE : ∀ᶠ z in 𝓝 (0:Z),o (u z)∈e.source := by
    have hc : ContinuousAt o (u 0) := hu0.symm ▸ ho.continuousAt
    have h := hc.comp (x:=0) hu
    have heq : (o ∘ u) 0=0 := by change o (u 0)=0; rw [hu0,h0]
    have hn : e.source∈𝓝 ((o ∘ u) 0) := by rw [heq]; exact e.open_source.mem_nhds he0
    exact h hn
  have hN : {z:Z|z∈e.source ∧ π z∈k.target ∧ u z∈H ∧ f (o (u z))=f 0 ∧ o (u z)∈e.source}∈
      𝓝 (0:Z) := by
    filter_upwards [e.open_source.mem_nhds he0,huT,huH,huC,huE] with z hz ht hH' hC' he'
    exact ⟨hz,ht,hH',hC',he'⟩
  obtain ⟨V,hV,hVo,hV0⟩ := mem_nhds_iff.mp hN
  refine ⟨V,hVo,hV0,?_⟩
  intro x hx hfiber
  obtain ⟨hxE,hxT,hxH,hxC,hxO⟩ := hV hx
  refine ⟨u x,hxH,e.injOn hxO hxE ?_⟩
  have hπ : π (o (u x))=π x := by
    have heq := k.right_inv hxT
    change k (u x)=π x at heq
    rwa [hk] at heq
  change e (o (u x))=e x
  rw [he]
  exact Prod.ext hπ (by simp only [F,hxC,hfiber])

#print axioms residualDerivative_split
#print axioms exists_localFiber_in_orbit_of_exact_jets
end CannasHarness.Chapter28ActualResidualFiberIFT
