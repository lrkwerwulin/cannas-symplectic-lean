import CannasHarness.Chapter11HoferNativeRoundDiskBoundaryDistance

/-! The genuine leaf-closure issue in the printed three-mark
argument. Positive distance from the actual excluded set persists
in a limit, and removes only the explicitly allowed closure tips. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 8500000
noncomputable section
open Set Function Filter Topology Metric
open scoped Topology Filter
namespace CannasHarness.Smooth.Ch11HoferNativeBubble

variable {M : Type*} [MetricSpace M]

def nativeHofer76RegularLeafCore (Z L : Set M) (r : ℝ) : Set M :=
  closure L∩{p|r≤Metric.infDist p Z}

theorem native_hofer_76_actual_regular_leaf_core_isClosed (Z L : Set M) (r : ℝ) :
    IsClosed (nativeHofer76RegularLeafCore Z L r) :=
  isClosed_closure.inter (isClosed_le continuous_const (Metric.continuous_infDist_pt Z))

theorem native_hofer_76_actual_leaf_arc_closure_adds_only_excluded_tips
    (Z : Set M) (ℓ : ℝ→M) (hℓ : ContinuousOn ℓ (Icc (0:ℝ) 1)) (h₀ : ℓ 0∈Z) (h₁ : ℓ 1∈Z) :
    closure (ℓ '' Ioo (0:ℝ) 1)⊆(ℓ '' Ioo (0:ℝ) 1)∪Z := by
  have hK : IsCompact (ℓ '' Icc (0:ℝ) 1) := isCompact_Icc.image_of_continuousOn hℓ
  have hCl : closure (ℓ '' Ioo (0:ℝ) 1)⊆ℓ '' Icc (0:ℝ) 1 :=
    closure_minimal (image_mono Ioo_subset_Icc_self) hK.isClosed
  intro p hp
  obtain ⟨t,ht,rfl⟩ := hCl hp
  by_cases ht₀ : t=0
  · exact Or.inr (ht₀.symm ▸ h₀)
  by_cases ht₁ : t=1
  · exact Or.inr (ht₁.symm ▸ h₁)
  have htL : 0<t := lt_of_le_of_ne ht.1 (fun h=>ht₀ h.symm)
  have htR : t<1 := lt_of_le_of_ne ht.2 ht₁
  exact Or.inl ⟨t,⟨htL,htR⟩,rfl⟩

theorem native_hofer_76_actual_leaf_core_stays_in_regular_leaf
    {Z L : Set M} {r : ℝ} (hr : 0<r) (hClosure : closure L⊆L∪Z) :
    nativeHofer76RegularLeafCore Z L r⊆L := by
  intro p hp
  have hDist : r≤Metric.infDist p Z := hp.2
  rcases hClosure hp.1 with hL|hSingular
  · exact hL
  · have hZ := Metric.infDist_zero_of_mem hSingular
    exact False.elim (hr.not_ge (hZ ▸ hDist))

theorem native_hofer_76_actual_marked_regular_leaf_limit
    {X : Type*} {l : Filter X} [NeBot l] {Z L : Set M} {r : ℝ}
    (hr : 0<r) (hClosure : closure L⊆L∪Z)
    (f : X→M) (p : M) (hLim : Tendsto f l (𝓝 p))
    (hMarked : ∀ᶠ n in l,f n∈L ∧ r≤Metric.infDist (f n) Z) :
    p∈L ∧ r≤Metric.infDist p Z := by
  have hEvt : ∀ᶠ n in l,f n∈nativeHofer76RegularLeafCore Z L r :=
    hMarked.mono (fun _ h=>⟨subset_closure h.1,h.2⟩)
  have hp := (native_hofer_76_actual_regular_leaf_core_isClosed Z L r).mem_of_tendsto hLim hEvt
  exact ⟨native_hofer_76_actual_leaf_core_stays_in_regular_leaf hr hClosure hp,hp.2⟩

theorem native_hofer_76_actual_metric_limit_point_of_uniform_convergence
    {X : Type*} {K : Set X} (f : ℕ→X→M) (g : X→M)
    (hApprox : ∀ δ>0,∀ᶠ n in atTop,∀ x∈K,dist (f n x) (g x)<δ)
    {x : X} (hx : x∈K) : Tendsto (fun n=>f n x) atTop (𝓝 (g x)) :=
  Metric.tendsto_nhds.mpr (fun δ hδ=>(hApprox δ hδ).mono (fun _ h=>h x hx))

theorem native_hofer_76_actual_metric_uniform_limit_continuousOn
    {X : Type*} [MetricSpace X] {K : Set X} (f : ℕ→X→M) (g : X→M)
    (hf : ∀ n,ContinuousOn (f n) K)
    (hApprox : ∀ δ>0,∀ᶠ n in atTop,∀ x∈K,dist (f n x) (g x)<δ) :
    ContinuousOn g K := by
  rw [Metric.continuousOn_iff]
  intro x hx ε hε
  obtain ⟨n,hn⟩ := (hApprox (ε/3) (by positivity)).exists
  obtain ⟨δ,hδ,hLoc⟩ := (Metric.continuousOn_iff.mp (hf n)) x hx (ε/3) (by positivity)
  refine ⟨δ,hδ,?_⟩
  intro y hy hxy
  have h₁ : dist (g y) (f n y)<ε/3 := by simpa only [dist_comm] using hn y hy
  have h₂ := hLoc y hy hxy
  have h₃ := hn x hx
  have hA := dist_triangle (g y) (f n y) (g x)
  have hB := dist_triangle (f n y) (f n x) (g x)
  linarith only [h₁,h₂,h₃,hA,hB]

#print axioms native_hofer_76_actual_leaf_arc_closure_adds_only_excluded_tips
#print axioms native_hofer_76_actual_marked_regular_leaf_limit
#print axioms native_hofer_76_actual_metric_uniform_limit_continuousOn
end CannasHarness.Smooth.Ch11HoferNativeBubble
