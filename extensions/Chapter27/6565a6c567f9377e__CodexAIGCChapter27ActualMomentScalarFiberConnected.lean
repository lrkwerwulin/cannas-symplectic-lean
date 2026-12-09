import CannasHarness.CodexAIGCChapter27MomentSingleComponentSlices
import CannasHarness.CodexAIGCChapter27QuotientCenteredHeightChart
import CannasHarness.CodexAIGCChapter27HeightChartInjectivity

open Set
open scoped Manifold ContDiff Topology

namespace CannasHarness.Smooth.Ch27ActualMomentScalarFiberConnected

open Ch27MomentFiniteLevelComponents Ch27MomentConnectedHeightGerms Ch27MomentHeightBoxAll
open Ch27MomentSingleComponentSlices Ch27TorusNativeOneParameter Ch27PeriodOneTorusLieGroup
open CannasHarness.Chapter27LevelComponentQuotient CannasHarness.Chapter27QuotientCenteredHeightChart
open CannasHarness.Chapter27LocalHeightSigns CannasHarness.Chapter27SignedHeightInterval

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]

/-- Scalar fiber connectedness for the actual Hamiltonian torus moment
component on a compact connected symplectic manifold. The proof uses
local interval charts on the genuine fiber-component quotient and the
previously verified abstract chart-to-injectivity theorem. -/
theorem actualMomentComponent_connected_nonempty_fiber (n : ℕ)
    [T2Space M] [CompactSpace M] [PreconnectedSpace M] :
    letI := periodOneTorusChartedSpace n
    letI := periodOneTorus_lieGroup n
    ∀ (ψ : SmoothAction (TorusVector n) (PeriodOneGroup n) E M)
      (w : SymplecticForm E M) (μ : M → TorusVector n →L[ℝ] ℝ)
      (_hm : IsMomentMap ψ w μ) (_hψ : ψ.IsSymplectic w) (X : TorusVector n),
      let H : M → ℝ := fun q ↦ μ q X
      ∀ c ∈ Set.range H, IsConnected (H ⁻¹' {c}) := by
  letI := periodOneTorusChartedSpace n
  letI := periodOneTorus_lieGroup n
  classical
  intro ψ w μ hm hψ X
  dsimp only
  let H : M → ℝ := fun q ↦ μ q X
  let L : (TorusVector n →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ X
  have hSmooth : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,ℝ) ∞ H := L.contDiff.contMDiff.comp hm.smooth
  have hH : Continuous H := hSmooth.continuous
  have hSlab (c : ℝ) : IsCompact (H ⁻¹' Icc (c-1) (c+1)) :=
    (isClosed_Icc.preimage hH).isCompact
  have hF (c : ℝ) : IsCompact (H ⁻¹' {c}) :=
    (isClosed_singleton.preimage hH).isCompact
  have hFin (c : ℝ) := actualMomentComponent_compactLevel_finite_components n ψ w μ hm hψ X c (hF c)
  letI : T2Space (ComponentQuotient H) :=
    t2_componentQuotient_of_compact_slabs H hH hSlab (fun c ↦ (hFin c).1) (fun c ↦ (hFin c).2)
  letI : PreconnectedSpace (ComponentQuotient H) := preconnectedSpace_iff_univ.mpr (by
    rw [← Set.image_univ_of_surjective (project_surjective H)]
    exact isPreconnected_univ.image (project H) (continuous_project H).continuousOn)
  have hChart (p : M) :
      ∃ (A : Set (ComponentQuotient H)) (J : Set ℝ),
        IsOpen A ∧ project H p ∈ A ∧ J.OrdConnected ∧
          ∃ e : A ≃ₜ J, ∀ q : A, (e q : ℝ) = descendedHeight H q.val := by
    let c := H p
    let F := H ⁻¹' {c}
    let C := connectedComponentIn F p
    have hpC : p ∈ C := componentRel_refl H p
    have hCsub : C ⊆ F := connectedComponentIn_subset _ _
    obtain ⟨W,d,hoW,_,_,_,hWC,hSingle⟩ :=
      actualMomentComponent_compactSlab_singleComponentSlices n ψ w μ hm hψ X p
        1 (by norm_num) (hSlab c)
    have hpW : p ∈ W := by
      have h := hpC
      change p ∈ connectedComponentIn (H ⁻¹' {H p}) p at h
      rw [← hWC] at h
      exact h.1
    have hSat : ∀ q ∈ W, ∀ z, componentRel H q z → z ∈ W := by
      intro q hq z hz
      have hq' : q ∈ W ∩ H ⁻¹' {H q} := ⟨hq,rfl⟩
      have hz' := hz
      change z ∈ connectedComponentIn (H ⁻¹' {H q}) q at hz'
      rw [← hSingle (H q) q hq'] at hz'
      exact hz'.1
    have hWq : IsOpen (project H '' W) := isOpen_project_image hoW hSat
    have hInj : Set.InjOn (descendedHeight H) (project H '' W) := by
      rintro _ ⟨q,hq,rfl⟩ _ ⟨z,hz,rfl⟩ he
      have hv : H q = H z := he
      apply project_eq_iff.mpr
      change z ∈ connectedComponentIn (H ⁻¹' {H q}) q
      rw [← hSingle (H q) q ⟨hq,rfl⟩]
      exact ⟨hz,hv.symm⟩
    obtain ⟨U,r,pos,neg,hr,hoU,hpU,hUW,_,hImg,hsec,_⟩ :=
      actualMomentComponent_every_point_has_height_box n ψ w μ hm hψ X p W hoW hpW
    obtain ⟨σ,hσ,hσ0,hval⟩ := hsec
    have hFlags := signedBox_iff_intrinsic H hr hoU hpU hImg σ hσ hσ0 (fun t ht ↦ (hval t ht).2)
    have hGood (q : C) :
        ∃ B : Set M, IsOpen B ∧ q.val ∈ B ∧
          ∀ z ∈ B, (c < H z → pos) ∧ (H z < c → neg) := by
      have hqc : H q.val = c := hCsub q.property
      have hh := actualMomentComponent_intrinsicSides_constantOnPreconnectedLevel n ψ w μ hm hψ X
        c C hCsub isPreconnected_connectedComponentIn p hpC q.val q.property
      obtain ⟨B,s,pos',neg',hs,hoB,hqB,_,_,hIB,hsecB,_⟩ :=
        actualMomentComponent_every_point_has_height_box n ψ w μ hm hψ X q.val univ isOpen_univ (mem_univ _)
      obtain ⟨τ,hτ,hτq,hvB⟩ := hsecB
      have hF' := signedBox_iff_intrinsic H hs hoB hqB hIB τ hτ hτq (fun t ht ↦ (hvB t ht).2)
      refine ⟨B,hoB,hqB,?_⟩
      intro z hz
      have ht : H z ∈ H '' B := ⟨z,hz,rfl⟩
      rw [hIB] at ht
      obtain ⟨a,ha,he⟩ := ht
      have ha' : (if neg' then -(s^2) < a else 0 ≤ a) ∧
          (if pos' then a < s^2 else a ≤ 0) := ha
      have he' : c+a = H z := (congrArg (fun t : ℝ ↦ t+a) hqc).symm.trans he
      constructor
      · intro h
        have hk : pos' := by
          by_contra hnot
          have hle : a ≤ 0 := by simpa only [if_neg hnot] using ha'.2
          linarith
        exact hFlags.1.mp (hh.1.mp (hF'.1.mpr hk))
      · intro h
        have hk : neg' := by
          by_contra hnot
          have hle : 0 ≤ a := by simpa only [if_neg hnot] using ha'.1
          linarith
        exact hFlags.2.mp (hh.2.mp (hF'.2.mpr hk))
    choose B hoB hxB hB using hGood
    let O := ⋃ q : C, B q
    have hO : IsOpen O := isOpen_iUnion hoB
    have hCO : C ⊆ O := fun q hq ↦ mem_iUnion.mpr ⟨⟨q,hq⟩,hxB ⟨q,hq⟩⟩
    have hSide (z : M) (hz : z ∈ O) : (c < H z → pos) ∧ (H z < c → neg) := by
      obtain ⟨q,hq⟩ := mem_iUnion.mp hz
      exact hB q z hq
    exact open_heightChart_of_centered_box H hH p W U O r pos neg hr hWq hUW hpU hInj
      hO hCO hSide hImg σ hσ hσ0 hval
  have hInject : Function.Injective (descendedHeight H) := by
    apply CannasHarness.Chapter27.injective_of_open_heightCharts
    intro a
    obtain ⟨p,rfl⟩ := project_surjective H a
    exact hChart p
  rintro c ⟨p,hp⟩
  change H p = c at hp
  have hpF : p ∈ H ⁻¹' {c} := hp
  have hEq : connectedComponentIn (H ⁻¹' {c}) p = H ⁻¹' {c} := by
    apply subset_antisymm (connectedComponentIn_subset _ _)
    intro q hq
    have hqc : H q = c := hq
    have eq : project H p = project H q := hInject (hp.trans hqc.symm)
    have hh := project_eq_iff.mp eq
    change q ∈ connectedComponentIn (H ⁻¹' {H p}) p at hh
    rwa [hp] at hh
  rw [← hEq]
  exact isConnected_connectedComponentIn_iff.mpr hpF

end CannasHarness.Smooth.Ch27ActualMomentScalarFiberConnected
