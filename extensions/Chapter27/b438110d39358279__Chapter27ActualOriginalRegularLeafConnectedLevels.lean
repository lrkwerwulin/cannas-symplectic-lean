import CannasHarness.Chapter27ActualInheritedLeafLevelGerms

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 15500000

noncomputable section
open Set Function Topology
open scoped ContDiff Manifold
namespace CannasHarness.Smooth.Ch27ActualRegularLeaf
open Ch27IntegerSubtorus Ch27ActualFiniteLevelStack
open CannasHarness.Chapter29StandardCircleProductManifold

section NativeOriginal
variable {I J M : Type*} [Fintype I] [Fintype J] {E : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [CompleteSpace E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
  [T2Space M] [CompactSpace M]

/-- Any real original moment height has preconnected levels on an
actual CONNECTED REGULAR projected moment leaf. The leaf has the
inherited topology; no symplectic, manifold structure, moment map of
its own, critical chart, local profile, or compact flow is postulated.
Lower connectedness is a scoped premise (provided later by rank
induction), not a conclusion here. -/
theorem actual_original_connected_regular_lower_leaf_height_levels :
    letI := standardCircleProductChartedSpace I
    ∀ (A : I → J → ℤ)
      (ψ : SmoothAction (CircleProductModel I) (I → Circle) E M)
      (w : SymplecticForm E M) (μ : M → CircleProductModel I →L[ℝ] ℝ),
      IsMomentMap ψ w μ → ∀ (X : CircleProductModel I) (ξ : CircleProductModel J →L[ℝ] ℝ),
        let P := fun q => integerTransposeCovector A (μ q)
        (∀ q : M, P q=ξ → Surjective (show E →L[ℝ] (CircleProductModel J →L[ℝ] ℝ) from
          mfderiv 𝓘(ℝ,E) 𝓘(ℝ,CircleProductModel J →L[ℝ] ℝ) P q)) →
        IsConnected {q : M | P q=ξ} →
        ∀ t : ℝ, IsPreconnected {q : M | P q=ξ ∧ μ q X=t} := by
  letI := standardCircleProductChartedSpace I
  intro A ψ w μ hμ X ξ P hReg hConn
  let Q := {q : M // P q=ξ}
  let f : M → ℝ := fun q => μ q X
  let g : Q → ℝ := fun q => f (q : M)
  have hP := actual_lower_moment_contMDiff A μ hμ.smooth
  have hf : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,ℝ) ∞ f := hμ.smooth.clm_apply contMDiff_const
  have hClosed : IsClosed {q : M | P q=ξ} := isClosed_eq hP.continuous continuous_const
  letI : CompactSpace Q := isCompact_iff_compactSpace.mp hClosed.isCompact
  letI : ConnectedSpace Q := isConnected_iff_connectedSpace.mp hConn
  have hCharts (ξ' : CircleProductModel J →L[ℝ] ℝ) (q : {q : M // P q=ξ'})
      (hqR : Surjective (show E →L[ℝ] (CircleProductModel J →L[ℝ] ℝ) from
        mfderiv 𝓘(ℝ,E) 𝓘(ℝ,CircleProductModel J →L[ℝ] ℝ) P (q : M))) :
      HasInheritedSignedHeightChart (fun z : {z : M // P z=ξ'} => f (z : M)) q ∨
      HasInheritedRegularHeightChart (fun z : {z : M // P z=ξ'} => f (z : M)) q := by
    rcases q with ⟨p,hp⟩
    subst ξ'
    by_cases hK : ∀ v : E, mfderiv 𝓘(ℝ,E) 𝓘(ℝ,CircleProductModel J →L[ℝ] ℝ) P p v=0 →
        mfderiv 𝓘(ℝ,E) 𝓘(ℝ,ℝ) f p v=0
    · exact Or.inl (actual_relative_signed_chart_on_original_inherited_leaf P hP f p
        (actual_original_lower_leaf_signed_axis A ψ w μ hμ X p hqR hK))
    · have hN : ∃ v : E, mfderiv 𝓘(ℝ,E) 𝓘(ℝ,CircleProductModel J →L[ℝ] ℝ) P p v=0 ∧
          mfderiv 𝓘(ℝ,E) 𝓘(ℝ,ℝ) f p v≠0 := by push Not at hK; exact hK
      exact Or.inr (actual_original_inherited_leaf_regular_height_chart P hP f hf p hqR hN)
  have hLev := actual_compact_inherited_signed_or_regular_levels_connected g
    (hf.continuous.comp continuous_subtype_val) (fun q => hCharts ξ q (hReg q q.property))
  intro t
  have hImg : Subtype.val '' (g ⁻¹' ({t} : Set ℝ)) = {q : M | P q=ξ ∧ μ q X=t} := by
    ext q
    constructor
    · rintro ⟨a,ha,rfl⟩
      exact ⟨a.property,mem_singleton_iff.mp ha⟩
    · rintro ⟨hq,ht⟩
      exact ⟨⟨q,hq⟩,mem_singleton_iff.mpr ht,rfl⟩
  rw [← hImg]
  exact (hLev t).image _ continuous_subtype_val.continuousOn

end NativeOriginal

section Interval
variable {Q : Type*} [TopologicalSpace Q] [CompactSpace Q] [ConnectedSpace Q]

/-- An actual closed sub-band in a compact connected source with
connected levels is connected whenever both endpoint heights are
attained. This is the closed-band form used in the rational-line
contradiction, with a genuine compact quotient. -/
theorem actual_connected_level_range_closed_subband (f : Q → ℝ) (hf : Continuous f)
    (hFib : ∀ t : ℝ, IsPreconnected (f ⁻¹' ({t} : Set ℝ))) (a b : ℝ)
    (hab : a≤b) (ha : a∈range f) (hb : b∈range f) :
    IsConnected (f ⁻¹' Icc a b) := by
  let K := f ⁻¹' Icc a b
  have hK : IsCompact K := (isClosed_Icc.preimage hf).isCompact
  have hImg : f '' K=Icc a b := by
    refine subset_antisymm (fun _ ⟨q,hq,hϕ⟩ => hϕ ▸ hq) ?_
    have hRan := isPreconnected_univ.image f hf.continuousOn
    rw [image_univ] at hRan
    intro t ht
    obtain ⟨q,hq⟩ := hRan.Icc_subset ha hb ht
    exact ⟨q,(show f q∈Icc a b from hq.symm ▸ ht),hq⟩
  apply actual_compact_set_connected_of_image_and_fibers K hK f hf.continuousOn
  · rw [hImg]
    exact isConnected_Icc hab
  · intro t ht
    have hT : t∈Icc a b := hImg ▸ ht
    have he : K ∩ f ⁻¹' ({t} : Set ℝ)=f ⁻¹' ({t} : Set ℝ) := by
      apply inter_eq_right.mpr
      intro q hq
      exact (show f q∈Icc a b from (mem_singleton_iff.mp hq).symm ▸ hT)
    rw [he]
    obtain ⟨q,_hq,hEq⟩ := ht
    exact ⟨⟨q,mem_singleton_iff.mpr hEq⟩,hFib t⟩

end Interval

#print axioms actual_original_connected_regular_lower_leaf_height_levels
#print axioms actual_connected_level_range_closed_subband
end CannasHarness.Smooth.Ch27ActualRegularLeaf
