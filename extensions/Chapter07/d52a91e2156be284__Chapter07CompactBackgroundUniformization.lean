import CannasHarness.CodexAIGCChapter06CompactFlowUniformization
import CannasHarness.Chapter18NativeLocalFlowGermRepair

/-! Actual uniformization against a genuine complete background outside a compact set. This is supporting ODE geometry, not yet a relative Moser flow. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3500000

noncomputable section

open Set Filter Topology
open scoped ContDiff Manifold

namespace CannasHarness.Smooth.Ch07CompactBackgroundUniformization

open Ch06UniformSmoothFlow Ch06CompactFlowUniformization Ch18NativeLocalFlowGermRepair

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M]

local notation "IE" => 𝓘(ℝ,E)
local notation "IT" => (ModelWithCorners.prod 𝓘(ℝ,ℝ) 𝓘(ℝ,E))

variable [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M]

/-- Finite-radius gluing near the genuine compact deviation set,
using the ACTUAL background curves on its open complement. -/
theorem uniformLocal_of_compactBackground
    (V : (x : M) → TangentSpace IE x)
    (hV : ContMDiff IE 𝓘(ℝ,E).tangent 1 (fun x ↦ (⟨x,V x⟩ : TangentBundle IE M)))
    (K : Set M) (hK : IsCompact K)
    (B : ℝ×M→M) (hB : ContMDiff IT IE ∞ B)
    (hB0 : ∀ x : M,B (0,x)=x)
    (hBcurve : ∀ x∉K,IsMIntegralCurve (I := IE) (fun t=>B (t,x)) V)
    (hlocal : ∀ p : M, Nonempty (LocalFlowGerm V p)) :
    Nonempty (UniformLocalFlow V) := by
  classical
  let L (p : M) : LocalFlowGerm V p := Classical.choice (hlocal p)
  have hCover : K ⊆ ⋃ p : M, (L p).neighborhood :=
    fun p _ ↦ mem_iUnion.mpr ⟨p,(L p).mem_neighborhood⟩
  obtain ⟨s,hs⟩ := hK.elim_finite_subcover (fun p : M ↦ (L p).neighborhood)
    (fun p ↦ (L p).isOpen_neighborhood) hCover
  have hcov (x : M) (hx : x ∈ K) : ∃ p ∈ s, x ∈ (L p).neighborhood := by
    obtain ⟨p,hp,hxU⟩ := mem_iUnion₂.mp (hs hx)
    exact ⟨p,hp,hxU⟩
  let A : Finset ℝ := insert 1 (s.image fun p ↦ (L p).radius)
  have hA : A.Nonempty := ⟨1,Finset.mem_insert_self _ _⟩
  let ε : ℝ := A.min' hA
  have hε : 0 < ε := by
    have he : ε ∈ A := Finset.min'_mem _ _
    rcases Finset.mem_insert.mp he with h|h
    · rw [h]
      exact zero_lt_one
    · obtain ⟨p,_,hp⟩ := Finset.mem_image.mp h
      exact hp ▸ (L p).positive
  let I := Ioo (-ε) ε
  have h0 : (0 : ℝ) ∈ I := ⟨neg_lt_zero.mpr hε,hε⟩
  have hεle (p : M) (hp : p ∈ s) : ε ≤ (L p).radius :=
    Finset.min'_le A _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hp))
  have hI (p : M) (hp : p ∈ s) : I ⊆ Ioo (-(L p).radius) (L p).radius :=
    Ioo_subset_Ioo (neg_le_neg (hεle p hp)) (hεle p hp)
  let j (x : M) (hx : x ∈ K) := Classical.choose (hcov x hx)
  have hj (x : M) (hx : x ∈ K) : j x hx ∈ s ∧ x ∈ (L (j x hx)).neighborhood :=
    Classical.choose_spec (hcov x hx)
  let g : ℝ × M → M := fun z ↦ if hx : z.2 ∈ K then (L (j z.2 hx)).timeMap z else B z
  have hStart (x : M) : g (0,x) = x := by
    by_cases hx : x ∈ K
    · exact (dif_pos hx).trans ((L (j x hx)).initial x (hj x hx).2)
    · exact (dif_neg hx).trans (hB0 x)
  have hCurve (x : M) : IsMIntegralCurveOn (I := IE) (fun t ↦ g (t,x)) V I := by
    by_cases hx : x ∈ K
    · simpa only [g,dif_pos hx] using
        ((L (j x hx)).equation x (hj x hx).2).mono (hI (j x hx) (hj x hx).1)
    · simpa only [g,dif_neg hx] using (hBcurve x hx).isMIntegralCurveOn I
  have hCompare (p : M) (hp : p ∈ s) (x : M) (hx : x ∈ (L p).neighborhood)
      (t : ℝ) (ht : t ∈ I) : g (t,x) = (L p).timeMap (t,x) :=
    isMIntegralCurveOn_Ioo_eqOn_of_contMDiff_boundaryless h0 hV (hCurve x)
      (((L p).equation x hx).mono (hI p hp)) ((hStart x).trans ((L p).initial x hx).symm) ht
  refine ⟨⟨ε,hε,g,?_,hStart,hCurve⟩⟩
  rintro ⟨t,x⟩ htx
  by_cases hx : x ∈ K
  · let p := j x hx
    have hp : p ∈ s := (hj x hx).1
    have hxU : x ∈ (L p).neighborhood := (hj x hx).2
    have hm : (t,x) ∈ Ioo (-(L p).radius) (L p).radius ×ˢ (L p).neighborhood :=
      ⟨hI p hp htx.1,hxU⟩
    have hM : ContMDiffAt IT IE ∞ (L p).timeMap (t,x) :=
      (L p).smooth.contMDiffAt
        ((isOpen_Ioo.prod (L p).isOpen_neighborhood).mem_nhds hm)
    have hn : ∀ᶠ z : ℝ × M in 𝓝 (t,x), z ∈ I ×ˢ (L p).neighborhood :=
      (isOpen_Ioo.prod (L p).isOpen_neighborhood).mem_nhds
        (show (t,x) ∈ I ×ˢ (L p).neighborhood from ⟨htx.1,hxU⟩)
    exact (hM.congr_of_eventuallyEq (hn.mono fun z hz ↦ hCompare p hp z.2 hz.2 z.1 hz.1)).contMDiffWithinAt
  · have hn : ∀ᶠ z : ℝ × M in 𝓝 (t,x), z.2 ∈ Kᶜ :=
      continuous_snd.continuousAt.preimage_mem_nhds (hK.isClosed.isOpen_compl.mem_nhds hx)
    have hS : ContMDiffAt IT IE ∞ B (t,x) := hB (t,x)
    exact (hS.congr_of_eventuallyEq (hn.mono fun _ hz ↦ dif_neg hz)).contMDiffWithinAt

/-- A complete native flow from genuine local germs and an actual
complete smooth background outside the compact deviation set. -/
theorem globalSmoothFlow_of_compactBackground
    (V : (x : M) → TangentSpace IE x)
    (hV : ContMDiff IE 𝓘(ℝ,E).tangent 1 (fun x ↦ (⟨x,V x⟩ : TangentBundle IE M)))
    (K : Set M) (hK : IsCompact K)
    (B : ℝ×M→M) (hB : ContMDiff IT IE ∞ B)
    (hB0 : ∀ x : M,B (0,x)=x)
    (hBcurve : ∀ x∉K,IsMIntegralCurve (I := IE) (fun t=>B (t,x)) V)
    (hlocal : ∀ p : M, Nonempty (LocalFlowGerm V p)) :
    ∃ ρ : Isotopy E M,
      (∀ x : M, IsMIntegralCurve (I := IE) (fun t ↦ ρ.atTime t x) V) ∧
      (∀ s t : ℝ, ∀ x : M, ρ.atTime (s+t) x = ρ.atTime s (ρ.atTime t x)) := by
  obtain ⟨U⟩ := uniformLocal_of_compactBackground V hV K hK B hB hB0 hBcurve hlocal
  obtain ⟨ρ,hρ,hGrp,_⟩ := globalSmoothFlow_of_uniformLocal V hV U
  exact ⟨ρ,hρ,hGrp⟩

/-- The original native ODE local germs are internally constructed,
not left as providers. Only the actual complete-background data remains
for this general supporting theorem. -/
theorem global_native_flow_of_compactBackground [FiniteDimensional ℝ E]
    (V : SmoothVectorField E M) (K : Set M) (hK : IsCompact K)
    (B : ℝ×M→M) (hB : ContMDiff IT IE ∞ B)
    (hB0 : ∀ x : M,B (0,x)=x)
    (hBcurve : ∀ x∉K,IsMIntegralCurve (I := IE) (fun t=>B (t,x)) V.atPoint) :
    ∃ ρ : Isotopy E M,
      (∀ x : M,IsMIntegralCurve (I := IE) (fun t=>ρ.atTime t x) V.atPoint) ∧
      ∀ s t : ℝ,∀ x : M,ρ.atTime (s+t) x=ρ.atTime s (ρ.atTime t x) :=
  globalSmoothFlow_of_compactBackground V.atPoint (V.smooth.of_le (by simp)) K hK B hB hB0 hBcurve
    (fun p=>exists_localFlowGerm V p)

#print axioms uniformLocal_of_compactBackground
#print axioms globalSmoothFlow_of_compactBackground
#print axioms global_native_flow_of_compactBackground
end CannasHarness.Smooth.Ch07CompactBackgroundUniformization
