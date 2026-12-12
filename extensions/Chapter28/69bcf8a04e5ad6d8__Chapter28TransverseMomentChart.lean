import CannasHarness.Chapter28RegularToricFree
import CannasHarness.CodexAIGCChapter23SliceSmoothInverse

/-!
# Actual transverse slice reparameterized by the original moment

The already checked generic action slice is NOT re-proved. At an actual
regular toric point its complementary slice has invertible original moment
differential. The inverse-function theorem then gives an actual smooth
moment-value chart, retaining the same original action product.
-/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1400000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Topology
open scoped ContDiff Manifold
namespace CannasHarness.Chapter28TransverseMomentChart
open CannasHarness.Smooth
open CannasHarness.Smooth.Ch23MomentImage
open CannasHarness.Smooth.Ch23ProperSlice
open CannasHarness.Chapter28RegularToricOrbitGeometry

private theorem restriction_bijective {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (L : E →L[ℝ] F) (hL : Function.Surjective L)
    (K : Submodule ℝ E) (hK : IsCompl L.ker K) :
    Function.Bijective (L.comp K.subtypeL) := by
  constructor
  · change Function.Injective (L.comp K.subtypeL).toLinearMap
    apply LinearMap.ker_eq_bot.mp
    apply le_antisymm
    · intro v hv
      have hm : v.val ∈ L.ker ⊓ K := ⟨hv,v.property⟩
      rw [hK.inf_eq_bot] at hm
      change v = 0
      exact Subtype.ext ((Submodule.mem_bot ℝ).mp hm)
    · exact bot_le
  · intro ξ
    obtain ⟨v,hv⟩ := hL ξ
    have hm : v ∈ L.ker ⊔ K := hK.sup_eq_top.symm ▸ Submodule.mem_top
    obtain ⟨o,ho,k,hk,hadd⟩ := Submodule.mem_sup.mp hm
    refine ⟨⟨k,hk⟩,?_⟩
    change L k = ξ
    calc
      L k = L (o+k) := by rw [map_add,show L o = 0 from ho,zero_add]
      _ = L v := congrArg L hadd
      _ = ξ := hv

section Slice
variable {D E M : Type*}
  [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]

def sliceMoment (μ : M → D →L[ℝ] ℝ) (p : M) (K : Submodule ℝ E) : K → D →L[ℝ] ℝ :=
  μ ∘ chartSlice p K

omit [FiniteDimensional ℝ D] [FiniteDimensional ℝ E] in
/-- Exact derivative of the ORIGINAL moment on the actual original slice. -/
theorem sliceMoment_fderiv (μ : M → D →L[ℝ] ℝ)
    (hμ : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,D →L[ℝ] ℝ) ∞ μ) (p : M) (K : Submodule ℝ E) :
    fderiv ℝ (sliceMoment μ p K) 0 = (momentLinear (E := E) μ p).comp K.subtypeL := by
  have hAt : MDifferentiableAt 𝓘(ℝ,E) 𝓘(ℝ,D →L[ℝ] ℝ) μ (chartSlice p K 0) := by
    rw [chartSlice_zero]
    exact hμ.mdifferentiableAt (by simp)
  have h := mfderiv_comp (0 : K) hAt ((chartSlice_smoothAt p K).mdifferentiableAt (by simp))
  rw [mfderiv_eq_fderiv,chartSlice_zero,chartSlice_mfderiv] at h
  exact h
end Slice

section Toric
variable {D G E M : Type*}
  [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [CommGroup G] [TopologicalSpace G] [ChartedSpace D G] [LieGroup 𝓘(ℝ,D) ∞ G]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
  [CompactSpace M] [ConnectedSpace M]

/-- Data of the old genuine action slice and its NEW actual-moment base chart. -/
structure TransverseMomentChart (ψ : SmoothAction D G E M) (μ : M → D →L[ℝ] ℝ) (p : M) where
  K : Submodule ℝ E
  complementary : IsCompl (orbitLinear ψ p).range K
  product : OpenPartialHomeomorph (G × K) M
  product_center : (1,0) ∈ product.source
  product_eq : EqOn product (chartSliceProduct ψ p K) product.source
  product_smooth : ContMDiffOn (𝓘(ℝ,D).prod 𝓘(ℝ,K)) 𝓘(ℝ,E) ∞ product product.source
  product_inverse_smooth : ContMDiffOn 𝓘(ℝ,E) (𝓘(ℝ,D).prod 𝓘(ℝ,K)) ∞ product.symm product.target
  base : OpenPartialHomeomorph K (D →L[ℝ] ℝ)
  base_center_mem : (0 : K) ∈ base.source
  base_center : base 0 = μ p
  base_eq : EqOn base (sliceMoment μ p K) base.source
  base_smooth : ContMDiffOn 𝓘(ℝ,K) 𝓘(ℝ,D →L[ℝ] ℝ) ∞ base base.source
  base_inverse_smooth : ContMDiffOn 𝓘(ℝ,D →L[ℝ] ℝ) 𝓘(ℝ,K) ∞ base.symm base.target
  base_source_in_product : ∀ k ∈ base.source, (1,k) ∈ product.source

/-- No slice, local section or action-coordinate hypothesis is supplied. -/
theorem exists_transverseMomentChart
    (ψ : SmoothAction D G E M) (w : SymplecticForm E M) (μ : M → D →L[ℝ] ℝ)
    (ht : IsSymplecticToric ψ w μ) (p : M)
    (hreg : Function.Surjective (momentLinear (E := E) μ p)) :
    Nonempty (TransverseMomentChart ψ μ p) := by
  have hj := (moment_surjective_iff_orbit_injective ψ w μ ht.moment_map p).mp hreg
  obtain ⟨K,hK,e,he,heq,heF,heI⟩ := exists_chartSliceLocalSmoothProduct ψ p hj
  have hO : (orbitLinear ψ p).range = (momentLinear (E := E) μ p).ker :=
    regular_toric_orbit_eq_momentKernel ψ w μ ht p hreg
  have hker : IsCompl (momentLinear (E := E) μ p).ker K := hO ▸ hK
  have hbij := restriction_bijective (momentLinear (E := E) μ p) hreg K hker
  let A : K ≃L[ℝ] (D →L[ℝ] ℝ) :=
    (LinearEquiv.ofBijective ((momentLinear (E := E) μ p).toLinearMap.domRestrict K) hbij).toContinuousLinearEquiv
  have hAD : A.toContinuousLinearMap = fderiv ℝ (sliceMoment μ p K) 0 := by
    rw [sliceMoment_fderiv μ ht.moment_map.smooth p K]
    ext v
    rfl
  let j : K → G × K := fun k ↦ (1,k)
  let V : Set K := j ⁻¹' e.source
  have hV : IsOpen V := e.open_source.preimage (continuous_const.prodMk continuous_id)
  have h0 : (0 : K) ∈ V := he
  have hjS : ContMDiff 𝓘(ℝ,K) (𝓘(ℝ,D).prod 𝓘(ℝ,K)) ∞ j :=
    contMDiff_const.prodMk contMDiff_id
  have hS : ContMDiffOn 𝓘(ℝ,K) 𝓘(ℝ,E) ∞ (chartSlice p K) V := by
    have hh := heF.comp hjS.contMDiffOn (fun _ hk ↦ hk)
    apply hh.congr
    intro k hk
    exact ((heq hk).trans (ψ.one (chartSlice p K k))).symm
  have hF : ContMDiffOn 𝓘(ℝ,K) 𝓘(ℝ,D →L[ℝ] ℝ) ∞ (sliceMoment μ p K) V :=
    ht.moment_map.smooth.comp_contMDiffOn hS
  have hAt : ContDiffAt ℝ ∞ (sliceMoment μ p K) 0 :=
    ((hF.contDiffOn) 0 h0).contDiffAt (hV.mem_nhds h0)
  letI : CompleteSpace K := FiniteDimensional.complete ℝ K
  have hDer : HasFDerivAt (sliceMoment μ p K) A.toContinuousLinearMap 0 := by
    rw [hAD]
    exact (hAt.differentiableAt (by simp)).hasFDerivAt
  let b₀ := hAt.toOpenPartialHomeomorph (sliceMoment μ p K) hDer (by simp)
  let a := b₀.restrOpen V hV
  have ha : (0 : K) ∈ a.source := ⟨hAt.mem_toOpenPartialHomeomorph_source hDer (by simp),h0⟩
  have haEq : (a : K → D →L[ℝ] ℝ) = sliceMoment μ p K := rfl
  have haF : ContMDiffOn 𝓘(ℝ,K) 𝓘(ℝ,D →L[ℝ] ℝ) ∞ a a.source :=
    (hF.mono (fun _ hk ↦ hk.2)).congr (fun _ _ ↦ rfl)
  have haA : A.toContinuousLinearMap = mfderiv 𝓘(ℝ,K) 𝓘(ℝ,D →L[ℝ] ℝ) a 0 := by
    rw [mfderiv_eq_fderiv,haEq]
    exact hAD
  obtain ⟨b,hb,hsub,hba,hbF,hbI⟩ := exists_smooth_inverse_shrink a 0 ha haF A haA
  have hbEq : EqOn b (sliceMoment μ p K) b.source := fun k hk ↦ (hba hk).trans (congrFun haEq k)
  have hb0 : b 0 = μ p := by
    rw [hbEq hb,sliceMoment,Function.comp_apply,chartSlice_zero]
  exact ⟨⟨K,hK,e,he,heq,heF,heI,b,hb,hb0,hbEq,hbF,hbI,fun k hk ↦ (hsub hk).2⟩⟩
end Toric
end CannasHarness.Chapter28TransverseMomentChart
