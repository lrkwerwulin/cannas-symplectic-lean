import CannasHarness.Chapter06RiemannianActualGeodesicChange
import CannasHarness.Chapter06RiemannianNativeGeodesicGerm

/-! Two actual finite-time geodesic branches in different charts
agree on a genuine open near-zero tangent neighborhood. -/

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 950000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Topology Bundle Metric
open scoped ContDiff Manifold
namespace CannasHarness.Smooth.Ch06RiemannianCoordinates

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {U : Set E} {g : E → Gram E} {x : E}

theorem SprayFlowGerm.unitPhase_stationary (A : SprayFlowGerm U g x)
    {y : E} (hy : (y,0) ∈ A.unitDomain) {t : ℝ} (ht : t ∈ Ioo (-2:ℝ) 2) :
    A.unitPhase (t,(y,0)) = (y,0) := by
  have hb : (y,(0:E)) ∈ ball (x,0) A.radius := by
    simpa only [SprayFlowGerm.unitDomain,mem_preimage,scalePhase_apply,smul_zero] using hy
  unfold SprayFlowGerm.unitPhase
  rw [show scalePhase A.clock⁻¹ (y,0) = (y,0) by simp [scalePhase_apply],
    A.stationary hb (A.clock_map ht)]
  simp [scalePhase_apply]

variable {M : Type*} [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M]

/-- Joint continuity and a compact time interval prove that the two
actual trajectories stay within a common Lipschitz chart region.
Uniqueness therefore identifies the actual solution, not just its
derivative or a coordinate-supplied terminal value. -/
theorem actualOverlap_trajectories_agree (G : SmoothRiemannianMetric E M) (p q : M)
    (A : ActualChartSprayGerm G p) (B : ActualChartSprayGerm G q)
    {y : E} (hy : y ∈ actualOverlap (E := E) p q)
    (hA0 : (y,0) ∈ A.unitDomain) (hB0 : (actualChange (E := E) p q y,0) ∈ B.unitDomain) :
    ∃ W : Set (E × E), IsOpen W ∧ (y,0) ∈ W ∧
      W ⊆ A.unitDomain ∧ MapsTo (actualPhaseChange (E := E) p q) W B.unitDomain ∧
      ∀ z ∈ W, ∀ t ∈ Icc (0:ℝ) 1,
        (A.unitPhase (t,z)).1 ∈ actualOverlap (E := E) p q ∧
        actualPhaseChange (E := E) p q (A.unitPhase (t,z)) =
          B.unitPhase (t,actualPhaseChange (E := E) p q z) := by
  let T := Ioo (-2:ℝ) 2
  let I := Ioo (-1:ℝ) (3/2)
  let J := Icc (-1:ℝ) (3/2)
  let k := chartGram G q
  let c := actualPhaseChange (E := E) p q
  let r : E × E := (y,0)
  let r' : E × E := (actualChange (E := E) p q y,0)
  let O := actualOverlap (E := E) p q ×ˢ (univ : Set E)
  have hO : IsOpen O := (actualOverlap_open (E := E) p q).prod isOpen_univ
  have hrO : r ∈ O := ⟨hy,trivial⟩
  have hcr : c r = r' := by simp [c,r,r',actualPhaseChange]
  have h0 : (0:ℝ) ∈ T := by constructor <;> norm_num
  have hR : r'.1 ∈ (extChartAt 𝓘(ℝ,E) q).target := by
    simpa only [B.unitPhase_initial hB0] using B.unitPhase_stays hB0 h0
  have hGq := actual_chart_metric G q
  have hIn : r' ∈ (extChartAt 𝓘(ℝ,E) q).target ×ˢ (univ : Set E) := ⟨hR,trivial⟩
  have hOo : IsOpen ((extChartAt 𝓘(ℝ,E) q).target ×ˢ (univ : Set E)) := hGq.open_target.prod isOpen_univ
  have hs : ContDiffAt ℝ 1 (spray k) r' :=
    ((spray_smooth hGq).contDiffAt (hOo.mem_nhds hIn)).of_le (by simp)
  obtain ⟨K,S,hS,hLip⟩ := hs.exists_lipschitzOnWith
  obtain ⟨L,hLS,hL,hrL⟩ := _root_.mem_nhds_iff.mp hS
  let D₀ := O ∩ A.unitDomain
  let D := D₀ ∩ c ⁻¹' B.unitDomain
  have hc : ContinuousOn c O := (actualPhaseChange_contDiffOn (E := E) p q).continuousOn
  have hD₀ : IsOpen D₀ := hO.inter A.unitDomain_open
  have hD : IsOpen D := (hc.mono inter_subset_left).isOpen_inter_preimage hD₀ B.unitDomain_open
  have hr : r ∈ D := ⟨⟨hrO,hA0⟩,by simpa only [mem_preimage,hcr] using hB0⟩
  have hTD : IsOpen (T ×ˢ D) := isOpen_Ioo.prod hD
  have hPA₀ : ContinuousOn A.unitPhase (T ×ˢ D) :=
    A.unitPhase_smooth.continuousOn.mono (fun _ h => ⟨h.1,h.2.1.2⟩)
  let D₁ := (T ×ˢ D) ∩ A.unitPhase ⁻¹' O
  have hD₁ : IsOpen D₁ := hPA₀.isOpen_inter_preimage hTD hO
  have hPA : ContinuousOn (c ∘ A.unitPhase) D₁ :=
    hc.comp (hPA₀.mono inter_subset_left) inter_subset_right
  let JD : ℝ × (E × E) → ℝ × (E × E) := fun z => (z.1,c z.2)
  have hJD : ContinuousOn JD (T ×ˢ D) :=
    continuousOn_fst.prodMk (hc.comp continuousOn_snd (fun _ h => h.2.1.1))
  have hPB : ContinuousOn (B.unitPhase ∘ JD) (T ×ˢ D) :=
    B.unitPhase_smooth.continuousOn.comp hJD (fun _ h => ⟨h.1,h.2.2⟩)
  let N := (D₁ ∩ (c ∘ A.unitPhase) ⁻¹' L) ∩ (B.unitPhase ∘ JD) ⁻¹' L
  have hN : IsOpen N :=
    (hPB.mono (inter_subset_left.trans inter_subset_left)).isOpen_inter_preimage
      (hPA.isOpen_inter_preimage hD₁ hL) hL
  have hJT : J ⊆ T := fun t ht => ⟨by linarith [ht.1],by linarith [ht.2]⟩
  have hJN : J ×ˢ ({r} : Set (E × E)) ⊆ N := by
    intro z hz
    rcases z with ⟨t,z⟩
    have hrz : z = r := hz.2
    subst z
    have ht : t ∈ T := hJT hz.1
    have hA : A.unitPhase (t,r) = r := A.unitPhase_stationary hA0 ht
    have hB : B.unitPhase (t,r') = r' := B.unitPhase_stationary hB0 ht
    refine ⟨⟨⟨⟨ht,hr⟩,?_⟩,?_⟩,?_⟩
    · simpa only [mem_preimage,hA] using hrO
    · simpa only [mem_preimage,Function.comp_apply,hA,hcr] using hrL
    · simpa only [mem_preimage,Function.comp_apply,JD,hcr,hB] using hrL
  obtain ⟨T',W,_,hWo,hJ',hrW,hTW⟩ :=
    generalized_tube_lemma (isCompact_Icc (a := (-1:ℝ)) (b := 3/2)) isCompact_singleton hN hJN
  have hW (z : E × E) (hz : z ∈ W) {s : ℝ} (hs : s ∈ J) : (s,z) ∈ N := hTW ⟨hJ' hs,hz⟩
  have h0J : (0:ℝ) ∈ J := by constructor <;> norm_num
  have hWD : W ⊆ D := fun z hz => (hW z hz h0J).1.1.1.2
  refine ⟨W,hWo,hrW (mem_singleton r),fun z hz => (hWD hz).1.2,fun z hz => (hWD hz).2,?_⟩
  intro z hz t ht
  have hIJ : I ⊆ J := Ioo_subset_Icc_self
  have h0I : (0:ℝ) ∈ I := by constructor <;> norm_num
  have htI : t ∈ I := ⟨by linarith [ht.1],by linarith [ht.2]⟩
  have hzA : z ∈ A.unitDomain := (hWD hz).1.2
  have hzB : c z ∈ B.unitDomain := (hWD hz).2
  let f : ℝ → E × E := fun s => c (A.unitPhase (s,z))
  let f' : ℝ → E × E := fun s => B.unitPhase (s,c z)
  have hEq0 : f 0 = f' 0 := by simp only [f,f',A.unitPhase_initial hzA,B.unitPhase_initial hzB]
  have hODE (s : ℝ) (hs : s ∈ I) : HasDerivAt f (spray k (f s)) s ∧ f s ∈ L := by
    have hP := hW z hz (hIJ hs)
    have hγ := A.unitPhase_solves hzA (hJT (hIJ hs))
    have ho : A.unitPhase (s,z) ∈ O := hP.1.1.2
    exact ⟨actualPhaseChange_solves G p q ho.1 hγ,hP.1.2⟩
  have hODE' (s : ℝ) (hs : s ∈ I) : HasDerivAt f' (spray k (f' s)) s ∧ f' s ∈ L := by
    exact ⟨B.unitPhase_solves hzB (hJT (hIJ hs)),(hW z hz (hIJ hs)).2⟩
  have ho : A.unitPhase (t,z) ∈ O := (hW z hz (hIJ htI)).1.1.2
  exact ⟨ho.1,
    ODE_solution_unique_of_mem_Ioo (v := fun _ : ℝ => spray k) (s := fun _ : ℝ => L)
      (fun _ _ => hLip.mono hLS) h0I hODE hODE' hEq0 htI⟩

#print axioms SprayFlowGerm.unitPhase_stationary
#print axioms actualOverlap_trajectories_agree
end CannasHarness.Smooth.Ch06RiemannianCoordinates
