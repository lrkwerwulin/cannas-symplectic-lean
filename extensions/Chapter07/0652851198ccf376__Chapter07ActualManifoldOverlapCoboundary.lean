import CannasHarness.CodexAIGCChapter01Manifold
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-! Actual finite smooth additive Čech gluing on a manifold, with a
genuine parameter set that may be a closed interval. The closed moment
base lemma from Chapter 28 applies to a vector space, not these varying
manifold charts. We construct the manifold partition, and treat actual
topological support before using overlap smoothness. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
open Set Filter Topology Function
open scoped ContDiff Manifold BigOperators

namespace CannasHarness.Smooth.Ch07ActualManifoldOverlapCoboundary

section ChartDomain
variable {E M : Type*} [TopologicalSpace E] [TopologicalSpace M] [ChartedSpace E M]

/-- The true domain in chart p corresponding to the ambient open patch U. -/
def chartPatch (U : Set M) (p : M) : Set E :=
  (chartAt E p).target ∩ (chartAt E p).symm ⁻¹' U

theorem chartPatch_open {U : Set M} (hU : IsOpen U) (p : M) :
    IsOpen (chartPatch (E := E) U p) :=
  (chartAt E p).isOpen_inter_preimage_symm hU

theorem chartPatch_self {U : Set M} {p : M} (hp : p∈U) :
    chartAt E p p∈chartPatch (E := E) U p := by
  refine ⟨(chartAt E p).map_source (mem_chart_source E p),?_⟩
  change (chartAt E p).symm (chartAt E p p)∈U
  rw [(chartAt E p).left_inv (mem_chart_source E p)]
  exact hp

theorem chartPatch_univ (p : M) :
    chartPatch (E := E) (univ : Set M) p = (chartAt E p).target := by
  simp [chartPatch]

end ChartDomain

variable {E M ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M]

def scalarInChart (F : ℝ×M→ℝ) (p : M) (z : ℝ×E) : ℝ :=
  F (z.1,(chartAt E p).symm z.2)

/-- Joint smoothness on the actual parameter set and all manifold charts of U. -/
def ScalarSmoothOn (F : ℝ×M→ℝ) (s : Set ℝ) (U : Set M) : Prop :=
  ∀p : M,ContDiffOn ℝ ∞ (scalarInChart (E := E) F p) (s×ˢchartPatch (E := E) U p)

/-- The localized analogue of the original Form.IsSmoothFamily. -/
def FormFamilySmoothOn {k : ℕ} (A : ℝ→Form E M k) (s : Set ℝ) (U : Set M) : Prop :=
  ∀p : M,ContDiffOn ℝ ∞ (fun z : ℝ×E=>(A z.1).inChart p z.2)
    (s×ˢchartPatch (E := E) U p)

theorem scalarSmoothOn_congr {F G : ℝ×M→ℝ} {s : Set ℝ} {U : Set M}
    (hF : ScalarSmoothOn (E := E) F s U)
    (hG : ∀t∈s,∀p∈U,G (t,p)=F (t,p)) :
    ScalarSmoothOn (E := E) G s U := by
  intro p
  exact (hF p).congr fun z hz=>hG z.1 hz.1 _ hz.2.2

variable [IsManifold 𝓘(ℝ,E) ∞ M] [Fintype ι]
local notation "IE" => 𝓘(ℝ,E)

def patchPotential (ρ : SmoothPartitionOfUnity ι IE M univ)
    (F : ι→ι→ℝ×M→ℝ) (i : ι) (z : ℝ×M) : ℝ :=
  ∑k,ρ k z.2 * F k i z

omit [IsManifold IE ∞ M] in
theorem patchPotential_difference {U : ι→Set M} {s : Set ℝ}
    (ρ : SmoothPartitionOfUnity ι IE M univ) (hρ : ρ.IsSubordinate U)
    (F : ι→ι→ℝ×M→ℝ)
    (hc : ∀i j k t,t∈s→∀x∈U i∩U j∩U k,F i j (t,x)+F j k (t,x)=F i k (t,x))
    (i j : ι) (t : ℝ) (ht : t∈s) (x : M) (hx : x∈U i∩U j) :
    patchPotential ρ F j (t,x)-patchPotential ρ F i (t,x)=F i j (t,x) := by
  classical
  unfold patchPotential
  rw [←Finset.sum_sub_distrib]
  calc
    (∑ k, (ρ k x * F k j (t,x)-ρ k x * F k i (t,x))) =
        ∑ k,ρ k x * F i j (t,x) := by
      apply Finset.sum_congr rfl
      intro k _hk
      by_cases h : x∈U k
      · rw [←mul_sub,←hc k i j t ht x ⟨⟨h,hx.1⟩,hx.2⟩,add_sub_cancel_left]
      · have hZero : ρ k x=0 := by
          by_contra hn
          exact h (hρ k (subset_tsupport _ hn))
        simp [hZero]
    _ = F i j (t,x) := by
      have hOne : ∑ k,ρ k x=1 := by
        simpa only [finsum_eq_sum_of_fintype] using ρ.sum_eq_one (mem_univ x)
      rw [←Finset.sum_mul,hOne,one_mul]

omit [Fintype ι] in
theorem weightedOverlap_smooth {U : ι→Set M} {s : Set ℝ}
    (ρ : SmoothPartitionOfUnity ι IE M univ) (hρ : ρ.IsSubordinate U)
    (hU : ∀i,IsOpen (U i)) (F : ι→ι→ℝ×M→ℝ)
    (hF : ∀i j,ScalarSmoothOn (E := E) (F i j) s (U i∩U j))
    (k i : ι) :
    ScalarSmoothOn (E := E) (fun z=>ρ k z.2*F k i z) s (U i) := by
  intro p z hz
  let e := chartAt E p
  let q := e.symm z.2
  have hq : q∈U i := hz.2.2
  let D := s×ˢchartPatch (E := E) (U i) p
  have hw : ContDiffOn ℝ ∞ (fun z : E=>ρ k (e.symm z)) e.target :=
    contMDiffOn_iff_contDiffOn.mp <|
      (ρ k).contMDiff.comp_contMDiffOn (contMDiffOn_chart_symm (I := IE))
  have hW : ContDiffWithinAt ℝ ∞ (fun w : ℝ×E=>ρ k (e.symm w.2)) D z :=
    (hw.comp contDiff_snd.contDiffOn (fun _ h=>h.2.1)) z hz
  change ContDiffWithinAt ℝ ∞
    (fun w : ℝ×E=>ρ k (e.symm w.2)*scalarInChart (E := E) (F k i) p w) D z
  by_cases hSupp : q∈tsupport (ρ k)
  · have hqk : q∈U k := hρ k hSupp
    have hP : chartPatch (E := E) (U k) p ∈ 𝓝 z.2 :=
      (chartPatch_open (hU k) p).mem_nhds ⟨hz.2.1,hqk⟩
    have hN : s×ˢchartPatch (E := E) (U k∩U i) p ∈ 𝓝[D] z := by
      have hProd : univ×ˢchartPatch (E := E) (U k) p ∈ 𝓝 z :=
        prod_mem_nhds (by simp) hP
      filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds hProd] with w hw hkw
      exact ⟨hw.1,hw.2.1,hkw.2.2,hw.2.2⟩
    exact hW.mul ((hF k i p z ⟨hz.1,hz.2.1,hqk,hq⟩).mono_of_mem_nhdsWithin hN)
  · let V := (tsupport (ρ k))ᶜ
    have hV : chartPatch (E := E) V p∈𝓝 z.2 :=
      (chartPatch_open (isClosed_tsupport (ρ k)).isOpen_compl p).mem_nhds ⟨hz.2.1,hSupp⟩
    have hProd : univ×ˢchartPatch (E := E) V p ∈ 𝓝 z :=
      prod_mem_nhds (by simp) hV
    have hZero {y : M} (hy : y∉tsupport (ρ k)) : ρ k y=0 := by
      by_contra hn
      exact hy (subset_tsupport _ hn)
    have hEq : (fun w : ℝ×E=>ρ k (e.symm w.2)*scalarInChart (E := E) (F k i) p w)
        =ᶠ[𝓝[D] z] (fun _=>0) := by
      filter_upwards [mem_nhdsWithin_of_mem_nhds hProd] with w hwi
      rw [hZero hwi.2.2,zero_mul]
    exact contDiff_const.contDiffWithinAt.congr_of_eventuallyEq hEq (by rw [hZero hSupp,zero_mul])

theorem patchPotential_smooth {U : ι→Set M} {s : Set ℝ}
    (ρ : SmoothPartitionOfUnity ι IE M univ) (hρ : ρ.IsSubordinate U)
    (hU : ∀i,IsOpen (U i)) (F : ι→ι→ℝ×M→ℝ)
    (hF : ∀i j,ScalarSmoothOn (E := E) (F i j) s (U i∩U j)) (i : ι) :
    ScalarSmoothOn (E := E) (patchPotential ρ F i) s (U i) := by
  intro p
  change ContDiffOn ℝ ∞ (fun z : ℝ×E=>∑k,ρ k ((chartAt E p).symm z.2)*
    F k i (z.1,(chartAt E p).symm z.2)) (s×ˢchartPatch (E := E) (U i) p)
  apply ContDiffOn.sum
  intro k _hk
  exact weightedOverlap_smooth ρ hρ hU F hF k i p

variable [FiniteDimensional ℝ E] [T2Space M] [SigmaCompactSpace M]

/-- Constructed jointly smooth local potentials solve the literal additive
cocycle on the true open cover. No partition weights or patch extensions
through seams are inputs. -/
theorem exists_manifold_smooth_overlap_coboundary
    (U : ι→Set M) (hU : ∀i,IsOpen (U i)) (hCover : (univ : Set M)⊆⋃i,U i)
    (s : Set ℝ) (F : ι→ι→ℝ×M→ℝ)
    (hF : ∀i j,ScalarSmoothOn (E := E) (F i j) s (U i∩U j))
    (hc : ∀i j k t,t∈s→∀x∈U i∩U j∩U k,F i j (t,x)+F j k (t,x)=F i k (t,x)) :
    ∃h : ι→ℝ×M→ℝ,(∀i,ScalarSmoothOn (E := E) (h i) s (U i)) ∧
      ∀i j t,t∈s→∀x∈U i∩U j,h j (t,x)-h i (t,x)=F i j (t,x) := by
  obtain ⟨ρ,hρ⟩ := SmoothPartitionOfUnity.exists_isSubordinate (I := IE)
    isClosed_univ U hU hCover
  exact ⟨patchPotential ρ F,patchPotential_smooth ρ hρ hU F hF,
    patchPotential_difference ρ hρ F hc⟩

#print axioms chartPatch_open
#print axioms patchPotential_difference
#print axioms weightedOverlap_smooth
#print axioms exists_manifold_smooth_overlap_coboundary
end CannasHarness.Smooth.Ch07ActualManifoldOverlapCoboundary

