import CannasHarness.Chapter27ActualNativeCompactCompleteFlow

/-! No compact ambient manifold is assumed. A finite native Picard
cover of the actual compact support, plus a genuine constant solution
on its open complement, gives a real uniform continuous short flow. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 18000000

noncomputable section
open Set Function Filter Topology Metric Manifold Bundle
open scoped ContDiff Manifold
namespace CannasHarness.Smooth.Ch30ActualCircleCoupling
open Ch27NativeCompactFlow

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M]
local notation "IE" => 𝓘(ℝ,E)
local notation "IR" => 𝓘(ℝ,ℝ)

/-- True native compact-support uniform local flow on potentially
noncompact M. Outside the compact set the local patch is exactly
constant, with real ODE law. On overlaps native uniqueness controls
changes in the selected chart, including the support boundary. -/
theorem exists_actual_uniform_compactly_supported_short_flow
    (V : SmoothVectorField E M) (K : Set M) (hK : IsCompact K)
    (hV : ∀ x∉K, V.atPoint x=0) :
    ∃ e > (0 : ℝ), ∃ Φ : M × ℝ → M,
      ContinuousOn Φ (univ ×ˢ Ioo (-e) e) ∧ (∀ x, Φ (x,0) = x) ∧
      ∀ x, IsMIntegralCurveOn (I := IE) (fun t => Φ (x,t)) V.atPoint (Ioo (-e) e) := by
  classical
  choose W hW hpW d hd Γ hΓc hΓ0 hΓderiv using exists_actual_native_local_picard_flow V
  obtain ⟨T,hT⟩ := hK.elim_finite_subcover W hW (fun p _ => mem_iUnion.mpr ⟨p,hpW p⟩)
  let J := Option ↥T
  let U : J → Set M := fun j => match j with
    | none => Kᶜ
    | some x => W x.1
  let R : J → ℝ := fun j => match j with
    | none => 1
    | some x => d x.1
  let P : J → M × ℝ → M := fun j => match j with
    | none => Prod.fst
    | some x => Γ x.1
  have hU : ∀ j : J, IsOpen (U j) := by
    intro j
    cases j with
    | none => exact hK.isClosed.isOpen_compl
    | some x => exact hW x.1
  have hR : ∀ j : J, 0<R j := by
    intro j
    cases j with
    | none => exact zero_lt_one
    | some x => exact hd x.1
  have hPc (j : J) : ContinuousOn (P j) (U j ×ˢ Ioo (-R j) (R j)) := by
    cases j with
    | none => exact continuous_fst.continuousOn
    | some x => exact hΓc x.1
  have hP0 (j : J) : ∀ x∈U j, P j (x,0)=x := by
    cases j with
    | none => intro x _; rfl
    | some x => exact hΓ0 x.1
  have hPD (j : J) : ∀ x∈U j, IsMIntegralCurveOn (I:=IE)
      (fun t => P j (x,t)) V.atPoint (Ioo (-R j) (R j)) := by
    cases j with
    | none =>
      intro x hx t _ht
      have hv : V.atPoint x=0 := hV x hx
      change HasMFDerivWithinAt IR IE (fun _ : ℝ => x) (Ioo (-1 : ℝ) 1) t
        ((1 : ℝ →L[ℝ] ℝ).smulRight (V.atPoint x))
      rw [hv,ContinuousLinearMap.smulRight_zero]
      exact (hasMFDerivAt_const (I:=IR) (I':=IE) x t).hasMFDerivWithinAt
    | some x => exact hΓderiv x.1
  have hCover (x : M) : ∃ i : J, x∈U i := by
    by_cases hx : x∈K
    · obtain ⟨j,hj,hxj⟩ := mem_iUnion₂.mp (hT hx)
      exact ⟨some ⟨j,hj⟩,hxj⟩
    · exact ⟨none,hx⟩
  choose j hj using hCover
  have hRI : (Finset.univ.image R).Nonempty :=
    ⟨R (none:J),Finset.mem_image.mpr ⟨none,Finset.mem_univ _,rfl⟩⟩
  let e := (Finset.univ.image R).min' hRI
  have heMem : e∈Finset.univ.image R := (Finset.univ.image R).min'_mem hRI
  obtain ⟨k,_hk,hke⟩ := Finset.mem_image.mp heMem
  have he : 0<e := hke ▸ hR k
  have hle (i : J) : e≤R i :=
    (Finset.univ.image R).min'_le _ (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩)
  have hsub (i : J) : Ioo (-e) e⊆Ioo (-R i) (R i) :=
    Ioo_subset_Ioo (neg_le_neg (hle i)) (hle i)
  let Φ : M × ℝ → M := fun z => P (j z.1) z
  have hΦ0 (x : M) : Φ (x,0)=x := hP0 _ x (hj x)
  have hΦD (x : M) : IsMIntegralCurveOn (I:=IE) (fun t => Φ (x,t)) V.atPoint (Ioo (-e) e) :=
    (hPD _ x (hj x)).mono (hsub (j x))
  have h0 : (0 : ℝ)∈Ioo (-e) e := ⟨by linarith,he⟩
  have hAgree (i : J) (z : M×ℝ) (hz : z∈U i ×ˢ Ioo (-e) e) : Φ z=P i z := by
    obtain ⟨x,t⟩ := z
    exact actual_native_flow_eq_on_interval V (fun s => Φ (x,s)) (fun s => P i (x,s))
      (-e) e 0 h0 (hΦD x) ((hPD _ _ hz.1).mono (hsub i))
      ((hΦ0 x).trans (hP0 _ _ hz.1).symm) hz.2
  refine ⟨e,he,Φ,?_,hΦ0,hΦD⟩
  intro z hz
  let i := j z.1
  let D := U i ×ˢ Ioo (-e) e
  have hD : IsOpen D := (hU i).prod isOpen_Ioo
  have hzD : z∈D := ⟨hj z.1,hz.2⟩
  have hlocal : ContinuousOn (P i) D := (hPc i).mono (prod_mono_right (hsub i))
  have hAgree' : Φ=ᶠ[𝓝 z] P i :=
    Filter.mem_of_superset (hD.mem_nhds hzD) (fun y hy => hAgree i y hy)
  exact (((hlocal z hzD).continuousAt (hD.mem_nhds hzD)).congr_of_eventuallyEq
    hAgree').continuousWithinAt

#print axioms exists_actual_uniform_compactly_supported_short_flow
end CannasHarness.Smooth.Ch30ActualCircleCoupling
