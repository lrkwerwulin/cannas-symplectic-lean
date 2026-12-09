import CannasHarness.CodexAIGCChapter24NativeSquareSmoothPatch
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace

/-! The coordinate IFT supplies smooth inversion on the whole native
manifold patch, not just continuity of the inverse or a derivative at
the base point. -/

set_option autoImplicit false
noncomputable section
open scoped ContDiff Manifold Topology
open Set Filter Topology

namespace CannasHarness.Smooth.Ch24FiniteSlice

variable {H K X Y : Type*}
  [NormedAddCommGroup H] [NormedSpace ℝ H] [FiniteDimensional ℝ H]
  [NormedAddCommGroup K] [NormedSpace ℝ K]
  [TopologicalSpace X] [ChartedSpace H X] [IsManifold 𝓘(ℝ,H) ∞ X]
  [TopologicalSpace Y] [ChartedSpace K Y] [IsManifold 𝓘(ℝ,K) ∞ Y]

local notation "Iₓ" => 𝓘(ℝ,H)
local notation "Iᵧ" => 𝓘(ℝ,K)

/-- The actual square IFT in manifold charts, with two-sided native
smoothness on the entire open patch. The source is contained in the
specified smooth domain and the forward patch agrees with the
original map. -/
theorem exists_nativeSmoothInverse_of_bijective_mfderiv
    {f : X → Y} {p : X} (s : Set X) (hs : IsOpen s) (hpS : p ∈ s)
    (hf : ContMDiffOn Iₓ Iᵧ ∞ f s)
    (hB : Function.Bijective (mfderiv Iₓ Iᵧ f p)) :
    ∃ e : OpenPartialHomeomorph X Y, p ∈ e.source ∧ e.source ⊆ s ∧
      EqOn e f e.source ∧ ContMDiffOn Iₓ Iᵧ ∞ e e.source ∧
      ContMDiffOn Iᵧ Iₓ ∞ e.symm e.target := by
  let c := chartAt H p
  let b := chartAt K (f p)
  let u := c p
  let U := s ∩ f ⁻¹' b.source
  have hU : IsOpen U := hf.continuousOn.isOpen_inter_preimage hs b.open_source
  have hpc : p ∈ c.source := mem_chart_source H p
  have hpb : f p ∈ b.source := mem_chart_source K (f p)
  have hpU : p ∈ U := ⟨hpS,hpb⟩
  let W := c.target ∩ c.symm ⁻¹' U
  have hW : IsOpen W := c.isOpen_inter_preimage_symm hU
  have hWu : u ∈ W := ⟨c.map_source hpc,by
    change c.symm (c p) ∈ U
    rw [c.left_inv hpc]
    exact hpU⟩
  let F := writtenInExtChartAt Iₓ Iᵧ p f
  have hFun : F = b ∘ f ∘ c.symm := rfl
  have hcSm : ContMDiffOn Iₓ Iₓ ∞ c c.source := contMDiffOn_chart (I := Iₓ)
  have hcInv : ContMDiffOn Iₓ Iₓ ∞ c.symm c.target := contMDiffOn_chart_symm (I := Iₓ)
  have hbSm : ContMDiffOn Iᵧ Iᵧ ∞ b b.source := contMDiffOn_chart (I := Iᵧ)
  have hbInv : ContMDiffOn Iᵧ Iᵧ ∞ b.symm b.target := contMDiffOn_chart_symm (I := Iᵧ)
  have hF : ContDiffOn ℝ ∞ F W := by
    rw [hFun]
    exact (hbSm.comp (hf.comp (hcInv.mono inter_subset_left) (fun _ h ↦ h.2.1))
      (fun _ h ↦ h.2.2)).contDiffOn
  have hAt := (hf p hpS).contMDiffAt (hs.mem_nhds hpS)
  have hR : range Iₓ = univ := by rw [modelWithCornersSelf_coe,range_id]
  have hNative : (mfderiv Iₓ Iᵧ f p : H →L[ℝ] K) = fderiv ℝ F u := by
    unfold mfderiv
    rw [if_pos (hAt.mdifferentiableAt (by simp)),hR,fderivWithin_univ]
    rfl
  let T₀ : H ≃ₗ[ℝ] K := LinearEquiv.ofBijective (fderiv ℝ F u).toLinearMap (hNative ▸ hB)
  let T : H ≃L[ℝ] K := T₀.toContinuousLinearEquiv
  have hD : HasFDerivAt F (T : H →L[ℝ] K) u :=
    (((hF u hWu).contDiffAt (hW.mem_nhds hWu)).differentiableAt (by simp)).hasFDerivAt
  obtain ⟨d,hd,hdW,hdEq,hdSm,hdInv⟩ := squareSmoothPatch_of_equiv_derivative F T u W hW hWu hF hD
  have hEval (x : X) (hx : x ∈ c.source) : d (c x) = b (f x) := by
    rw [hdEq,hFun]
    change b (f (c.symm (c x))) = b (f x)
    rw [c.left_inv hx]
  let a := c.trans d
  let e := a.trans b.symm
  have hpE : p ∈ e.source := by
    refine ⟨⟨hpc,hd⟩,?_⟩
    change d (c p) ∈ b.target
    rw [hEval p hpc]
    exact b.map_source hpb
  have hES (x : X) (hx : x ∈ e.source) : x ∈ U := by
    have hh : c.symm (c x) ∈ U := (hdW hx.1.2).2
    rwa [c.left_inv hx.1.1] at hh
  have hEq : EqOn e f e.source := by
    intro x hx
    change b.symm (d (c x)) = f x
    rw [hEval x hx.1.1,b.left_inv (hES x hx).2]
  have haSm : ContMDiffOn Iₓ Iᵧ ∞ a a.source :=
    hdSm.contMDiffOn.comp (hcSm.mono inter_subset_left) inter_subset_right
  have haInv : ContMDiffOn Iᵧ Iₓ ∞ a.symm a.target :=
    hcInv.comp (hdInv.contMDiffOn.mono inter_subset_left) inter_subset_right
  exact ⟨e,hpE,fun x hx ↦ (hES x hx).1,hEq,
    hbInv.comp (haSm.mono inter_subset_left) inter_subset_right,
    haInv.comp (hbSm.mono inter_subset_left) inter_subset_right⟩

end CannasHarness.Smooth.Ch24FiniteSlice
