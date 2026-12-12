import CannasHarness.Chapter28ActualOrbitSectionTangent
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff

/-! Actual local inverse of the native orbit-section/transverse-slice
product. The group is not assumed free: section parameters remove its
actual stabilizer kernel. Associated-tube injectivity remains separate. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Topology
open scoped ContDiff Manifold
namespace CannasHarness.Chapter28ActualOrbitSliceProductInverse
open CannasHarness.Smooth
open CannasHarness.Smooth.Ch23ProperSlice
open CannasHarness.Chapter28ActualStabilizerTransverseSlice
open CannasHarness.Chapter28ActualOrbitLocalFactorization
open CannasHarness.Chapter28ActualOrbitSectionTangent

section Inversion
variable {H E M : Type*}
  [NormedAddCommGroup H] [NormedSpace ℝ H] [CompleteSpace H]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]

private theorem actual_inverse_from_native_chart (F : H → M) (O : Set H)
    (hO : IsOpen O) (x : H) (hx : x ∈ O) (p : M) (hCenter : F x = p)
    (hF : ContMDiffOn 𝓘(ℝ,H) 𝓘(ℝ,E) ∞ F O)
    (c : OpenPartialHomeomorph M E) (hp : p ∈ c.source)
    (hcF : ContMDiffOn 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ c c.source)
    (hcJet : mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) c p = ContinuousLinearMap.id ℝ E)
    (A : H ≃L[ℝ] E) (hA : A.toContinuousLinearMap = mfderiv 𝓘(ℝ,H) 𝓘(ℝ,E) F x) :
    ∃ e : OpenPartialHomeomorph H M, x ∈ e.source ∧ e.source ⊆ O ∧ EqOn e F e.source ∧
      ContMDiffOn 𝓘(ℝ,H) 𝓘(ℝ,E) ∞ e e.source ∧ ContMDiffOn 𝓘(ℝ,E) 𝓘(ℝ,H) ∞ e.symm e.target := by
  let U := O ∩ F ⁻¹' c.source
  have hU : IsOpen U := hF.continuousOn.isOpen_inter_preimage hO c.open_source
  have hxU : x ∈ U := ⟨hx,by change F x ∈ c.source; rw [hCenter]; exact hp⟩
  let g : H → E := c ∘ F
  have hg : ContDiffOn ℝ ∞ g U :=
    (hcF.comp (hF.mono inter_subset_left) (fun _ hy ↦ hy.2)).contDiffOn
  have hgAt := (hg x hxU).contDiffAt (hU.mem_nhds hxU)
  have hFAt := (hF x hx).contMDiffAt (hO.mem_nhds hx)
  have hcAt := (hcF p hp).contMDiffAt (c.open_source.mem_nhds hp)
  have hd := mfderiv_comp x
    (show MDifferentiableAt 𝓘(ℝ,E) 𝓘(ℝ,E) c (F x) from hCenter.symm ▸ hcAt.mdifferentiableAt (by simp))
    (hFAt.mdifferentiableAt (by simp))
  rw [hCenter] at hd
  change (mfderiv 𝓘(ℝ,H) 𝓘(ℝ,E) g x : H →L[ℝ] E) =
    (mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) c p : E →L[ℝ] E).comp
      (mfderiv 𝓘(ℝ,H) 𝓘(ℝ,E) F x : H →L[ℝ] E) at hd
  erw [hcJet,ContinuousLinearMap.id_comp,mfderiv_eq_fderiv,← hA] at hd
  have hDer : HasFDerivAt g A.toContinuousLinearMap x := hd ▸ (hgAt.differentiableAt (by simp)).hasFDerivAt
  let u₀ := hgAt.toOpenPartialHomeomorph g hDer (by simp)
  let u := u₀.restrOpen U hU
  have hxu : x ∈ u.source := ⟨hgAt.mem_toOpenPartialHomeomorph_source hDer (by simp),hxU⟩
  let d := u.trans c.symm
  have hxd : x ∈ d.source := by
    refine ⟨hxu,?_⟩
    change c (F x) ∈ c.target
    exact c.map_source hxU.2
  have hSub : d.source ⊆ O := fun _ hy ↦ hy.1.2.1
  have hEq : EqOn d F d.source := by
    intro y hy
    change c.symm (c (F y)) = F y
    exact c.left_inv hy.1.2.2
  have hDF : ContMDiffOn 𝓘(ℝ,H) 𝓘(ℝ,E) ∞ d d.source := (hF.mono hSub).congr hEq
  have hEqGerm : (d : H → M) =ᶠ[𝓝 x] F := Filter.eventuallyEq_of_mem (d.open_source.mem_nhds hxd) hEq
  have hAD : A.toContinuousLinearMap = mfderiv 𝓘(ℝ,H) 𝓘(ℝ,E) d x := hA.trans hEqGerm.mfderiv_eq.symm
  obtain ⟨e,he,hEd,hE,hEF,hEI⟩ := exists_smooth_inverse_shrink d x hxd hDF A hAD
  exact ⟨e,he,hEd.trans hSub,fun y hy ↦ (hE hy).trans (hEq (hEd hy)),hEF,hEI⟩
end Inversion

variable {D E G : Type}
  [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [Group G] [TopologicalSpace G] [ChartedSpace D G] [LieGroup 𝓘(ℝ,D) ∞ G]
  [IsTopologicalGroup G] [CompactSpace G]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M]
local notation "I" => 𝓘(ℝ,E)
local notation "J" => 𝓘(ℝ,D)
variable (ψ : SmoothAction D G E M) (p : M)
variable {L N : Submodule ℝ E} (C : ActualStabilizerTransverseChart ψ p L N)
  (Q : ActualOrbitLocalFactorization ψ p)

def actualOrbitSliceProduct (z : Q.parameter × N) : M :=
  ψ.action (Q.sectionMap z.1) (C.chart.symm z.2.val)

def actualOrbitSliceProductDomain : Set (Q.parameter × N) :=
  Q.parameterDomain ×ˢ {v : N | v.val ∈ C.chart.target}

omit [FiniteDimensional ℝ D] [FiniteDimensional ℝ E] [LieGroup 𝓘(ℝ,D) ∞ G]
  [IsTopologicalGroup G] [CompactSpace G] [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M] in
theorem actualOrbitSliceProduct_smooth :
    ContMDiffOn ((𝓘(ℝ,Q.parameter)).prod 𝓘(ℝ,N)) I ∞ (actualOrbitSliceProduct ψ p C Q)
      (actualOrbitSliceProductDomain ψ p C Q) :=
  ψ.smooth.comp_contMDiffOn
    ((Q.section_smooth.comp contMDiffOn_fst (fun _ hz ↦ hz.1)).prodMk
      (C.slice_smooth.comp contMDiffOn_snd (fun _ hz ↦ hz.2)))

omit [FiniteDimensional ℝ D] [FiniteDimensional ℝ E] [LieGroup 𝓘(ℝ,D) ∞ G]
  [IsTopologicalGroup G] [CompactSpace G] [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M] in
theorem actualOrbitSliceProduct_native_derivative (v : Q.parameter × N) :
    (show E from mfderiv ((𝓘(ℝ,Q.parameter)).prod 𝓘(ℝ,N)) I (actualOrbitSliceProduct ψ p C Q) (Q.center,0) v) =
      (show E from mfderiv 𝓘(ℝ,Q.parameter) I (orbitSection ψ p Q) Q.center v.1) + v.2.val := by
  have hO : IsOpen (actualOrbitSliceProductDomain ψ p C Q) := Q.parameters_open.prod C.slice_domain_open
  have hx : (Q.center,(0 : N)) ∈ actualOrbitSliceProductDomain ψ p C Q := ⟨Q.parameters_center,C.slice_domain_zero⟩
  have hF := ((actualOrbitSliceProduct_smooth ψ p C Q) _ hx).contMDiffAt (hO.mem_nhds hx)
  have hL : (fun a : Q.parameter ↦ actualOrbitSliceProduct ψ p C Q (a,0)) = orbitSection ψ p Q := by
    funext a
    change ψ.action _ (C.chart.symm 0) = _
    rw [C.inverse_center]
    rfl
  have hR : (fun v : N ↦ actualOrbitSliceProduct ψ p C Q (Q.center,v)) = (fun v : N ↦ C.chart.symm v.val) := by
    funext v
    change ψ.action (Q.sectionMap Q.center) _ = _
    rw [Q.section_center,ψ.one]
  have hd := mfderiv_prod_eq_add_apply (v := v) (hF.mdifferentiableAt (by simp))
  rw [hL,hR,C.slice_native_derivative] at hd
  exact hd

omit [FiniteDimensional ℝ D] [LieGroup 𝓘(ℝ,D) ∞ G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space M] in
/-- The actual native orbit/slice map has a true C-infinity local
inverse, even for a nonfree action. A tube/quotient equivalence is NOT
yet claimed; source is merely an open neighborhood of (center,0). -/
theorem exists_actual_orbit_slice_product_inverse
    (hL : L = (mfderiv J I (fun g : G ↦ ψ.action g p) 1).range) :
    ∃ e : OpenPartialHomeomorph (Q.parameter × N) M, (Q.center,(0 : N)) ∈ e.source ∧
      e.source ⊆ actualOrbitSliceProductDomain ψ p C Q ∧
      EqOn e (actualOrbitSliceProduct ψ p C Q) e.source ∧
      ContMDiffOn 𝓘(ℝ,Q.parameter × N) I ∞ e e.source ∧
      ContMDiffOn I 𝓘(ℝ,Q.parameter × N) ∞ e.symm e.target := by
  let S : Q.parameter →L[ℝ] E := mfderiv 𝓘(ℝ,Q.parameter) I (orbitSection ψ p Q) Q.center
  obtain ⟨hInj,hRange⟩ := orbitSection_native_immersion_and_range ψ p Q
  have hComp : IsCompl S.range N := by rw [hRange,← hL]; exact C.complement
  let sE : Q.parameter ≃ₗ[ℝ] S.range := LinearEquiv.ofInjective S.toLinearMap hInj
  let A : (Q.parameter × N) ≃L[ℝ] E :=
    ((sE.prodCongr (LinearEquiv.refl ℝ N)).trans (Submodule.prodEquivOfIsCompl S.range N hComp)).toContinuousLinearEquiv
  have hDer : A.toContinuousLinearMap =
      mfderiv 𝓘(ℝ,Q.parameter × N) I (actualOrbitSliceProduct ψ p C Q) (Q.center,0) := by
    rw [modelWithCornersSelf_prod,← chartedSpaceSelf_prod]
    apply ContinuousLinearMap.ext
    intro v
    exact (actualOrbitSliceProduct_native_derivative ψ p C Q v).symm
  have hO : IsOpen (actualOrbitSliceProductDomain ψ p C Q) := Q.parameters_open.prod C.slice_domain_open
  have hx : (Q.center,(0 : N)) ∈ actualOrbitSliceProductDomain ψ p C Q := ⟨Q.parameters_center,C.slice_domain_zero⟩
  have hF : ContMDiffOn 𝓘(ℝ,Q.parameter × N) I ∞ (actualOrbitSliceProduct ψ p C Q)
      (actualOrbitSliceProductDomain ψ p C Q) := by
    rw [modelWithCornersSelf_prod,← chartedSpaceSelf_prod]
    exact actualOrbitSliceProduct_smooth ψ p C Q
  have hCenter : actualOrbitSliceProduct ψ p C Q (Q.center,0) = p := by
    change ψ.action (Q.sectionMap Q.center) (C.chart.symm 0) = p
    rw [Q.section_center,C.inverse_center,ψ.one]
  exact actual_inverse_from_native_chart (actualOrbitSliceProduct ψ p C Q)
    (actualOrbitSliceProductDomain ψ p C Q) hO (Q.center,0) hx p hCenter hF
    C.chart C.center_source C.smooth C.chart_jet A hDer

end CannasHarness.Chapter28ActualOrbitSliceProductInverse
