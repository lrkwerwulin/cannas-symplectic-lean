import CannasHarness.Chapter05ReversibleFreeFlight
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Convex.Cone.Closure
import Mathlib.Analysis.Convex.Topology
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3500000
noncomputable section
open Set Filter Topology
open scoped Pointwise
namespace CannasHarness.Smooth.Ch05ActualInwardCone
variable {V:Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- Actual entry directions, not a supplied halfspace/normal. -/
def Entry (K:Set V) (p:V):Set V := {v | ∃ δ:ℝ,0<δ ∧ p+δ • v∈interior K}

theorem entry_isOpen (K:Set V) (p:V):IsOpen (Entry K p) := by
  rw [isOpen_iff_mem_nhds]
  rintro v ⟨δ,hδ,hv⟩
  have hc:Continuous (fun w:V => p+δ • w):=by fun_prop
  exact mem_of_superset (hc.continuousAt.preimage_mem_nhds (isOpen_interior.mem_nhds hv))
    (fun w hw => ⟨δ,hδ,hw⟩)

theorem entry_smul (K:Set V) (p:V) {c:ℝ} (hc:0<c) {v:V} (hv:v∈Entry K p):
    c • v∈Entry K p := by
  obtain ⟨δ,hδ,hv⟩:=hv
  refine ⟨δ/c,div_pos hδ hc,?_⟩
  simpa only [smul_smul,div_mul_cancel₀ _ hc.ne'] using hv

theorem entry_add (K:Set V) (hK:Convex ℝ K) (p:V) {v w:V}
    (hv:v∈Entry K p) (hw:w∈Entry K p):v+w∈Entry K p := by
  obtain ⟨δ,hδ,hv⟩:=hv
  obtain ⟨ε,hε,hw⟩:=hw
  have hd:0<δ+ε:=add_pos hδ hε
  have hsum:ε/(δ+ε)+δ/(δ+ε)=1:=by field_simp;ring
  have hi:=hK.interior hv hw (div_pos hε hd).le (div_pos hδ hd).le hsum
  refine ⟨δ*ε/(δ+ε),div_pos (mul_pos hδ hε) hd,?_⟩
  convert hi using 1
  calc
    p+(δ*ε/(δ+ε)) • (v+w)=
        (ε/(δ+ε)+δ/(δ+ε)) • p+(δ*ε/(δ+ε)) • (v+w) := by rw [hsum,one_smul]
    _=(ε/(δ+ε)) • (p+δ • v)+(δ/(δ+ε)) • (p+ε • w) := by module

def entryCone (K:Set V) (hK:Convex ℝ K) (p:V):ConvexCone ℝ V where
  carrier:=Entry K p
  smul_mem':=fun {_} hc {_} hv => entry_smul K p hc hv
  add_mem':=fun {_} hv {_} hw => entry_add K hK p hv hw

/-- Adding ANY true limiting entry direction to an actual entry remains
an actual entry. Openness is essential; no normal criterion is assumed. -/
theorem entry_add_closure (K:Set V) (hK:Convex ℝ K) (p:V) {v w:V}
    (hv:v∈Entry K p) (hw:w∈closure (Entry K p)):v+w∈Entry K p := by
  have h:v+w∈Entry K p+closure (Entry K p):=mem_add.mpr ⟨v,hv,w,hw,rfl⟩
  rw [(entry_isOpen K p).add_closure] at h
  obtain ⟨a,ha,b,hb,he⟩:=h
  rw [←he]
  exact entry_add K hK p ha hb

/-- Every actual displacement in the convex body is a limiting entry
direction whenever one interior point exists. -/
theorem body_sub_mem_entry_closure (K:Set V) (hK:Convex ℝ K) (p:V)
    (hn:(interior K).Nonempty) {q:V} (hq:q∈K):q-p∈closure (Entry K p) := by
  have hq':q∈closure (interior K):=by
    rw [hK.closure_interior_eq_closure_of_nonempty_interior hn]
    exact subset_closure hq
  have hc:Continuous (fun z:V => z-p):=by fun_prop
  exact map_mem_closure (f:=fun z:V => z-p) (s:=interior K) (t:=Entry K p) hc hq'
    (fun z hz => ⟨1,zero_lt_one,by simpa [sub_eq_add_neg,add_comm,add_left_comm,add_assoc] using hz⟩)

/-- Both actual tangent directions of a two-sided differentiable curve
in K lie in the closure of the TRUE entry cone. -/
theorem curve_tangent_entry_closure (K:Set V) (hK:Convex ℝ K) (p:V)
    (hn:(interior K).Nonempty) (γ:ℝ→V) (a:ℝ) (t:V)
    (hg:∀ s,γ s∈K) (hp:γ a=p) (hd:HasDerivAt γ t a):
    t∈closure (Entry K p) ∧ -t∈closure (Entry K p) := by
  constructor
  · apply isClosed_closure.mem_of_tendsto hd.tendsto_slope_zero_right
    filter_upwards [self_mem_nhdsWithin] with h (hh:0<h)
    change h⁻¹ • (γ (a+h)-γ a)∈(entryCone K hK p).closure
    rw [hp]
    exact (entryCone K hK p).closure.smul_mem (inv_pos.mpr hh)
      (body_sub_mem_entry_closure K hK p hn (hg _))
  · apply isClosed_closure.mem_of_tendsto hd.tendsto_slope_zero_left.neg
    filter_upwards [self_mem_nhdsWithin] with h (hh:h<0)
    change -(h⁻¹ • (γ (a+h)-γ a))∈(entryCone K hK p).closure
    rw [hp,←neg_smul]
    exact (entryCone K hK p).closure.smul_mem (neg_pos.mpr (inv_lt_zero.mpr hh))
      (body_sub_mem_entry_closure K hK p hn (hg _))

/-- Every multiple of the genuine tangent can be added to an inward
direction. This includes negative multiples, not just a one-sided cone. -/
theorem tangent_smul_mem_entry_closure (K:Set V) (hK:Convex ℝ K) (p:V)
    (hn:(interior K).Nonempty) (γ:ℝ→V) (a:ℝ) (t:V)
    (hg:∀ s,γ s∈K) (hp:γ a=p) (hd:HasDerivAt γ t a) (c:ℝ):
    c • t∈closure (Entry K p) := by
  have ht:=curve_tangent_entry_closure K hK p hn γ a t hg hp hd
  rcases lt_trichotomy 0 c with hc|hc|hc
  · exact (entryCone K hK p).closure.smul_mem hc ht.1
  · rw [←hc,zero_smul]
    change 0∈(entryCone K hK p).closure
    simpa only [add_neg_cancel] using (entryCone K hK p).closure.add_mem ht.1 ht.2
  · have hm: (-c) • (-t)∈(entryCone K hK p).closure:=
      (entryCone K hK p).closure.smul_mem (neg_pos.mpr hc) ht.2
    change c • t∈(entryCone K hK p).closure
    simpa only [neg_smul,smul_neg,neg_neg] using hm

#print axioms entry_isOpen
#print axioms entry_smul
#print axioms entry_add
#print axioms entry_add_closure
#print axioms body_sub_mem_entry_closure
#print axioms curve_tangent_entry_closure
#print axioms tangent_smul_mem_entry_closure
end CannasHarness.Smooth.Ch05ActualInwardCone
