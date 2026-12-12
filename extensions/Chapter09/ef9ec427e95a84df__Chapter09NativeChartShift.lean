import CannasHarness.Chapter09ChartCutoffTangentCoefficient
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2200000
set_option backward.isDefEq.respectTransparency false
noncomputable section
attribute [local instance] Classical.propDecidable
open Set Filter Topology
open scoped ContDiff Manifold
namespace CannasHarness.Smooth.Ch09NativeChartShift
open Ch09ChartCutoffTangentCoefficient
variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
local notation "I" => 𝓘(ℝ,E)
local notation "IR" => 𝓘(ℝ,ℝ)
local notation "IT" => ModelWithCorners.tangent I
local notation "IZ" => ModelWithCorners.prod (ModelWithCorners.tangent I) I

/-- The actual chart shift, with no chart value used to move a point
outside that chart. A zero displacement is exactly the identity. -/
def shift (c : M) (ρ : M→ℝ) (z : TangentBundle I M×M) : M :=
  if z.2∈(chartAt E c).source then
    (chartAt E c).symm ((chartAt E c) z.2+coefficient c ρ z.1) else z.2

/-- Real domain for the chart translation: away from cutoff support it
is identity, otherwise both original and translated chart points must
belong to the actual source/target. -/
def domain (c : M) (ρ : M→ℝ) : Set (TangentBundle I M×M) :=
  {z | z.1.proj∉tsupport ρ ∨
    (z.2∈(chartAt E c).source ∧
      (chartAt E c) z.2+coefficient c ρ z.1∈(chartAt E c).target)}

theorem coefficient_outside_support (c : M) (ρ : M→ℝ)
    (u : TangentBundle I M) (hu : u.proj∉tsupport ρ) : coefficient c ρ u=0 := by
  apply coefficient_zero_of_weight_zero c ρ u
  by_contra h
  exact hu (subset_closure h)

theorem shift_of_zero_coefficient (c : M) (ρ : M→ℝ)
    (z : TangentBundle I M×M) (hz : coefficient c ρ z.1=0) : shift c ρ z=z.2 := by
  by_cases hq : z.2∈(chartAt E c).source
  · simp only [shift,if_pos hq,hz,add_zero]
    exact (chartAt E c).left_inv hq
  · simp only [shift,if_neg hq]

theorem shift_zero (c : M) (ρ : M→ℝ) (p q : M) :
    shift c ρ ((⟨p,0⟩ : TangentBundle I M),q)=q :=
  shift_of_zero_coefficient c ρ _ (coefficient_at_zero c ρ p)

theorem zero_diagonal_mem_domain (c : M) (ρ : M→ℝ)
    (hs : tsupport ρ⊆(chartAt E c).source) (p : M) :
    ((⟨p,0⟩ : TangentBundle I M),p)∈domain c ρ := by
  by_cases hp : p∈tsupport ρ
  · refine Or.inr ⟨hs hp,?_⟩
    rw [coefficient_at_zero,add_zero]
    exact (chartAt E c).map_source (hs hp)
  · exact Or.inl hp

theorem domain_open (c : M) (ρ : M→ℝ)
    (hρ : ContMDiff I IR ∞ ρ) (hs : tsupport ρ⊆(chartAt E c).source) :
    IsOpen (domain (E := E) c ρ) := by
  have hcoeff : ContMDiff IZ I ∞
      (fun z : TangentBundle I M×M=>coefficient c ρ z.1) :=
    (coefficient_smooth c ρ hρ hs).comp contMDiff_fst
  have hbase : ContMDiff IZ I ∞ (fun z : TangentBundle I M×M=>z.1.proj) :=
    (Bundle.contMDiff_proj (IB := I) (n := ∞) (TangentSpace I)).comp contMDiff_fst
  rw [isOpen_iff_mem_nhds]
  intro z hz
  rcases hz with hp | ⟨hq,ht⟩
  · exact Filter.mem_of_superset
      (hbase.continuous.continuousAt ((isClosed_tsupport ρ).isOpen_compl.mem_nhds hp))
      (fun w hw=>Or.inl hw)
  · have hc : ContMDiffAt IZ I ∞
        (fun w : TangentBundle I M×M=>(chartAt E c) w.2) z :=
      (contMDiffAt_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas c) hq).comp z contMDiffAt_snd
    have htarget := (hc.add hcoeff.contMDiffAt).continuousAt
      ((chartAt E c).open_target.mem_nhds ht)
    have hsource := continuous_snd.continuousAt ((chartAt E c).open_source.mem_nhds hq)
    exact Filter.mem_of_superset (inter_mem hsource htarget) (fun w hw=>Or.inr hw)

theorem shift_smoothAt (c : M) (ρ : M→ℝ)
    (hρ : ContMDiff I IR ∞ ρ) (hs : tsupport ρ⊆(chartAt E c).source)
    (z : TangentBundle I M×M) (hz : z∈domain c ρ) :
    ContMDiffAt IZ I ∞ (shift (E := E) c ρ) z := by
  have hcoeff : ContMDiff IZ I ∞
      (fun w : TangentBundle I M×M=>coefficient c ρ w.1) :=
    (coefficient_smooth c ρ hρ hs).comp contMDiff_fst
  by_cases hq : z.2∈(chartAt E c).source
  · have ht : (chartAt E c) z.2+coefficient c ρ z.1∈(chartAt E c).target := by
      rcases hz with hp | hboth
      · rw [coefficient_outside_support c ρ z.1 hp,add_zero]
        exact (chartAt E c).map_source hq
      · exact hboth.2
    have hc : ContMDiffAt IZ I ∞
        (fun w : TangentBundle I M×M=>(chartAt E c) w.2) z :=
      (contMDiffAt_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas c) hq).comp z contMDiffAt_snd
    have hi : ContMDiffAt I I ∞ (chartAt E c).symm
        ((chartAt E c) z.2+coefficient c ρ z.1) :=
      contMDiffAt_symm_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas c) ht
    have hh := hi.comp z (hc.add hcoeff.contMDiffAt)
    have hsource : ∀ᶠ w : TangentBundle I M×M in 𝓝 z,w.2∈(chartAt E c).source :=
      continuous_snd.continuousAt ((chartAt E c).open_source.mem_nhds hq)
    have heq : shift c ρ =ᶠ[𝓝 z]
        (fun w : TangentBundle I M×M=>(chartAt E c).symm
          ((chartAt E c) w.2+coefficient c ρ w.1)) :=
      hsource.mono (fun w hw=>by simp only [shift,if_pos hw])
    exact hh.congr_of_eventuallyEq heq
  · have hp : z.1.proj∉tsupport ρ := hz.elim id (fun h=>False.elim (hq h.1))
    have hbase : ContMDiff IZ I ∞ (fun w : TangentBundle I M×M=>w.1.proj) :=
      (Bundle.contMDiff_proj (IB := I) (n := ∞) (TangentSpace I)).comp contMDiff_fst
    have hn : ∀ᶠ w : TangentBundle I M×M in 𝓝 z,w.1.proj∉tsupport ρ :=
      hbase.continuous.continuousAt ((isClosed_tsupport ρ).isOpen_compl.mem_nhds hp)
    have heq : shift c ρ =ᶠ[𝓝 z] (Prod.snd : TangentBundle I M×M→M) :=
      hn.mono (fun w hw=>shift_of_zero_coefficient c ρ w
        (coefficient_outside_support c ρ w.1 hw))
    exact contMDiffAt_snd.congr_of_eventuallyEq heq

theorem shift_smoothOn (c : M) (ρ : M→ℝ)
    (hρ : ContMDiff I IR ∞ ρ) (hs : tsupport ρ⊆(chartAt E c).source) :
    ContMDiffOn IZ I ∞ (shift (E := E) c ρ) (domain c ρ) :=
  fun z hz=>(shift_smoothAt c ρ hρ hs z hz).contMDiffWithinAt

#print axioms shift_zero
#print axioms zero_diagonal_mem_domain
#print axioms domain_open
#print axioms shift_smoothAt
#print axioms shift_smoothOn
end CannasHarness.Smooth.Ch09NativeChartShift
