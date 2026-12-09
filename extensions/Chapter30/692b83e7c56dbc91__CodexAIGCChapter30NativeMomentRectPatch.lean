import CannasHarness.CodexAIGCChapter23SmoothFiberChart
import CannasHarness.CodexAIGCChapter30NativeProperMomentRegular

/-! A genuine local rectangular moment patch in the original ambient
manifold. This uses the actual §23.2 implicit-function regular product,
restricted to an open rectangle. It is not a global collar on the
whole level and does not assert an equivariant gluing of the patches. -/

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 6500000

noncomputable section
open scoped ContDiff Manifold Topology
open Set Filter Function
open CannasHarness.Smooth
open CannasHarness.Smooth.Ch23MomentImage
open CannasHarness.Smooth.Ch30CartanPrincipal

namespace CannasHarness.Smooth.Ch30NativeMoser

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    [FiniteDimensional ℝ E]

local notation "IE" => 𝓘(ℝ,E)
local notation "IR" => 𝓘(ℝ,ℝ)

/-- An actual restriction of the regular normal form to a product
of two open sets. Its inverse has the original moment as first
coordinate, including the literal zero slice through the given point. -/
theorem nativeRegularZeroMoment_exists_rectangularPatch
    (μ : M → ℝ) (hμ : ContMDiff IE IR ∞ μ) (p : M) (h0 : μ p = 0)
    (hreg : Function.Surjective (mfderiv IE IR μ p : E →L[ℝ] ℝ)) :
    let c := chartAt E p
    let K := (fderiv ℝ (μ ∘ c.symm) (c p)).ker
    ∃ (r : ℝ) (U : Set K) (d : OpenPartialHomeomorph M (ℝ × K)),
      0 < r ∧ IsOpen U ∧ (0 : K) ∈ U ∧ p ∈ d.source ∧
      d.target = (Set.Ioo (-r) r) ×ˢ U ∧ d p = ((0:ℝ),(0:K)) ∧
      (∀ q ∈ d.source, (d q).1 = μ q) ∧
      (∀ (t : ℝ) (k : K), t ∈ Set.Ioo (-r) r → k ∈ U → μ (d.symm (t,k)) = t) ∧
      ContMDiffOn IE 𝓘(ℝ,ℝ×K) ∞ d d.source ∧
      ContMDiffOn 𝓘(ℝ,ℝ×K) IE ∞ d.symm d.target := by
  dsimp only
  let c := chartAt E p
  let K := (fderiv ℝ (μ ∘ c.symm) (c p)).ker
  obtain ⟨e,hep,he0,hμe,he,hes⟩ := regular_smooth_local_product μ hμ p hreg
  have hep0 : e p = ((0:ℝ),(0:K)) := he0.trans (Prod.ext h0 rfl)
  have hz : ((0:ℝ),(0:K)) ∈ e.target := hep0 ▸ e.map_source hep
  obtain ⟨I,U,hIo,hI0,hUo,hU0,hIU⟩ := mem_nhds_prod_iff'.mp (e.open_target.mem_nhds hz)
  obtain ⟨r,hr,hrI⟩ := Metric.mem_nhds_iff.mp (hIo.mem_nhds hI0)
  have hIr : Set.Ioo (-r) r ⊆ I := by rwa [← Real.ball_zero_eq_Ioo]
  let W : Set (ℝ × K) := Set.Ioo (-r) r ×ˢ U
  have hWo : IsOpen W := isOpen_Ioo.prod hUo
  have hWt : W ⊆ e.target := (Set.prod_mono hIr Set.Subset.rfl).trans hIU
  let d := (e.symm.restrOpen W hWo).symm
  have hdt : d.target = W := by
    change (e.symm.restrOpen W hWo).source = W
    rw [e.symm.restrOpen_source]
    exact inter_eq_right.mpr hWt
  have hds : d.source ⊆ e.source := by
    intro q hq
    have hw : d q ∈ W := hdt ▸ d.map_source hq
    have hs := e.map_target (hWt hw : e q ∈ e.target)
    change d.symm (d q) ∈ e.source at hs
    rwa [d.left_inv hq] at hs
  have hW0 : ((0:ℝ),(0:K)) ∈ W := ⟨⟨by linarith,hr⟩,hU0⟩
  have hdp : p ∈ d.source := by
    have hv : e p ∈ d.target := hdt.symm ▸ (hep0.symm ▸ hW0)
    have hv' := d.map_target hv
    change e.symm (e p) ∈ d.source at hv'
    rwa [e.left_inv hep] at hv'
  have hrect (t : ℝ) (k : K) (ht : t ∈ Set.Ioo (-r) r) (hk : k ∈ U) :
      μ (d.symm (t,k)) = t := by
    have htk : (t,k) ∈ d.target := hdt.symm ▸ (show (t,k) ∈ W from ⟨ht,hk⟩)
    have hs := hμe (d.symm (t,k)) (hds (d.map_target htk))
    change (d (d.symm (t,k))).1 = μ (d.symm (t,k)) at hs
    exact hs.symm.trans (congrArg Prod.fst (d.right_inv htk))
  refine ⟨r,U,d,hr,hUo,hU0,hdp,hdt,hep0,fun q hq => hμe q (hds hq),hrect,?_,?_⟩
  · exact he.mono hds
  · exact hes.mono (fun x hx => hWt (hdt ▸ hx))

/-- The neighborhood map above applies to the same original scalar
Hamiltonian moment at every free point of its actual zero level. -/
theorem nativeCircleZeroMoment_exists_rectangularPatch
    (a : NativeCircleAction E M) (w : SymplecticForm E M)
    (μ : M → ℝ) (hμ : ContMDiff IE IR ∞ μ)
    (hEq : NativePeriodOneMomentEquation a w μ) (p : M) (h0 : μ p = 0)
    (hFree : ∀ g : Circle, a.act g p = p → g = 1) :
    let c := chartAt E p
    let K := (fderiv ℝ (μ ∘ c.symm) (c p)).ker
    ∃ (r : ℝ) (U : Set K) (d : OpenPartialHomeomorph M (ℝ × K)),
      0 < r ∧ IsOpen U ∧ (0 : K) ∈ U ∧ p ∈ d.source ∧
      d.target = (Set.Ioo (-r) r) ×ˢ U ∧ d p = ((0:ℝ),(0:K)) ∧
      (∀ q ∈ d.source, (d q).1 = μ q) ∧
      (∀ (t : ℝ) (k : K), t ∈ Set.Ioo (-r) r → k ∈ U → μ (d.symm (t,k)) = t) ∧
      ContMDiffOn IE 𝓘(ℝ,ℝ×K) ∞ d d.source ∧
      ContMDiffOn 𝓘(ℝ,ℝ×K) IE ∞ d.symm d.target :=
  nativeRegularZeroMoment_exists_rectangularPatch μ hμ p h0
    (nativePeriodOneMoment_regular_of_free a w μ hEq p hFree)

omit [IsManifold 𝓘(ℝ,E) ∞ M] [FiniteDimensional ℝ E] in
/-- In the actual original manifold, the pushforward of the
coordinate time axis by the inverse patch has unit moment derivative.
This is a genuine local transverse tangent, not a prescribed splitting. -/
theorem nativeMomentPatch_inverse_transverse
    {K : Type*} [NormedAddCommGroup K] [NormedSpace ℝ K]
    (μ : M → ℝ) (hμ : ContMDiff IE IR ∞ μ)
    (d : OpenPartialHomeomorph M (ℝ × K))
    (hd : ContMDiffOn 𝓘(ℝ,ℝ×K) IE ∞ d.symm d.target)
    (hFirst : ∀ q ∈ d.source, (d q).1 = μ q)
    (y : ℝ × K) (hy : y ∈ d.target) :
    let D : E →L[ℝ] ℝ := mfderiv IE IR μ (d.symm y)
    let L : (ℝ×K) →L[ℝ] E := mfderiv 𝓘(ℝ,ℝ×K) IE d.symm y
    D (L (1,0)) = 1 := by
  let f : ℝ × K → ℝ := μ ∘ d.symm
  have hf (z : ℝ × K) (hz : z ∈ d.target) : f z = z.1 :=
    (hFirst _ (d.map_target hz)).symm.trans (congrArg Prod.fst (d.right_inv hz))
  have hG : f =ᶠ[𝓝 y] (@Prod.fst ℝ K) :=
    Filter.eventually_of_mem (d.open_target.mem_nhds hy) hf
  have hD : (mfderiv 𝓘(ℝ,ℝ×K) IR f y : (ℝ×K) →L[ℝ] ℝ) =
      ContinuousLinearMap.fst ℝ ℝ K := by
    calc
      _ = mfderiv 𝓘(ℝ,ℝ×K) IR (@Prod.fst ℝ K) y := hG.mfderiv_eq
      _ = _ := by rw [mfderiv_eq_fderiv,fderiv_fst]
  have hDiff : MDifferentiableAt 𝓘(ℝ,ℝ×K) IE d.symm y :=
    ((hd y hy).contMDiffAt (d.open_target.mem_nhds hy)).mdifferentiableAt (by simp)
  have hComp := mfderiv_comp y ((hμ (d.symm y)).mdifferentiableAt (by simp)) hDiff
  have h := congrArg (fun L : (ℝ×K) →L[ℝ] ℝ => L (1,0)) (hComp.symm.trans hD)
  exact h

/-- The corresponding topological product is with the literal open
patch in the central level, not with an auxiliary substitute fiber.
It preserves the moment coordinate and fixes that patch at time zero. -/
theorem nativeMomentRectangularPatch_literalFiberHomeomorph
    {K : Type*} [TopologicalSpace K]
    (μ : M → ℝ) (d : OpenPartialHomeomorph M (ℝ × K)) (r : ℝ) (U : Set K)
    (hr : 0 < r) (hdt : d.target = Set.Ioo (-r) r ×ˢ U)
    (hμ : ∀ q ∈ d.source, (d q).1 = μ q) :
    let T := Set.Ioo (-r) r
    let Z := {q : M // μ q = 0}
    let Z₀ : Set Z := Subtype.val ⁻¹' d.source
    ∃ H : d.source ≃ₜ T × Z₀,
      (∀ q : d.source, (H q).1.val = μ q.val) ∧
      (∀ z : Z₀, (H.symm (⟨0,⟨by linarith,hr⟩⟩,z)).val = z.val.val) := by
  dsimp only
  let T := Set.Ioo (-r) r
  let Z := {q : M // μ q = 0}
  let Z₀ : Set Z := Subtype.val ⁻¹' d.source
  have hz : (0:ℝ) ∈ T := ⟨by linarith,hr⟩
  have heU : {k : K | (0,k) ∈ d.target} = U := by
    ext k
    change (0,k) ∈ d.target ↔ k ∈ U
    rw [hdt]
    exact ⟨fun hk => hk.2,fun hk => ⟨hz,hk⟩⟩
  let h₁ : d.source ≃ₜ T × U :=
    d.toHomeomorphSourceTarget.trans ((Homeomorph.setCongr hdt).trans (Homeomorph.Set.prod T U))
  let h₂ : Z₀ ≃ₜ U :=
    (fiberPatchHomeomorph μ 0 d hμ).trans (Homeomorph.setCongr heU)
  let H : d.source ≃ₜ T × Z₀ :=
    h₁.trans (Homeomorph.prodCongr (Homeomorph.refl T) h₂.symm)
  have hMoment (q : d.source) : (H q).1.val = μ q.val := hμ q.val q.property
  refine ⟨H,hMoment,?_⟩
  intro z
  let q : d.source := ⟨z.val.val,z.property⟩
  have hc : H q = (⟨0,hz⟩,z) := by
    apply Prod.ext
    · apply Subtype.ext
      exact (hMoment q).trans z.val.property
    · have he : (h₁ q).2 = h₂ z := Subtype.ext rfl
      change h₂.symm (h₁ q).2 = z
      rw [he,h₂.symm_apply_apply]
  have hh := congrArg (fun y : T × Z₀ => H.symm y) hc
  rw [H.symm_apply_apply] at hh
  exact congrArg (fun v : d.source => v.val) hh.symm

end CannasHarness.Smooth.Ch30NativeMoser
