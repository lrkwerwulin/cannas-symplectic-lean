import CannasHarness.Chapter09FiniteChartLocalAddition
import Mathlib.Data.Finset.Sort
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
attribute [local instance] Classical.propDecidable
open Set Filter Topology
open scoped ContDiff Manifold
namespace CannasHarness.Smooth.Ch09LocallyFiniteChartComposition
open Ch09NativeChartShift Ch09FiniteChartLocalAddition
variable {E M ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
local notation "IE" => 𝓘(ℝ,E)
local notation "IT" => ModelWithCorners.tangent IE

/-- Deleting chart steps is legitimate only off their CLOSED cutoff
supports. Both actual function values and all translation-domain
conditions are preserved; zero-valued boundary weights are not used. -/
theorem filter_inactive (D : ι→Data (E := E) (M := M)) (L : List ι)
    (P : ι→Prop) [DecidablePred P] (u : TangentBundle IE M)
    (h : ∀ i∈L,¬P i→u.proj∉tsupport (D i).weight) :
    compose (L.map D) u=compose ((L.filter (fun i=>decide (P i))).map D) u ∧
      (u∈valid (L.map D) ↔ u∈valid ((L.filter (fun i=>decide (P i))).map D)) := by
  induction L with
  | nil => exact ⟨rfl,Iff.rfl⟩
  | cons a L ih =>
    have ht := ih (fun i hi=>h i (List.mem_cons_of_mem a hi))
    by_cases ha : P a
    · simp only [List.filter_cons,ha,decide_true,if_true,List.map_cons]
      constructor
      · change shift (D a).center (D a).weight (u,compose (L.map D) u)=_
        rw [ht.1]
        rfl
      · change (u∈valid (L.map D) ∧
          (u,compose (L.map D) u)∈domain (D a).center (D a).weight) ↔ _
        rw [ht.1,ht.2]
        rfl
    · have hout := h a (List.mem_cons_self) ha
      have hs : shift (D a).center (D a).weight (u,compose (L.map D) u)=
          compose (L.map D) u :=
        shift_of_zero_coefficient _ _ _ (coefficient_outside_support _ _ u hout)
      have hd : (u,compose (L.map D) u)∈domain (D a).center (D a).weight := Or.inl hout
      simp only [List.filter_cons,ha,decide_false,Bool.false_eq_true,if_false,List.map_cons]
      exact ⟨hs.trans ht.1,by
        change (u∈valid (L.map D) ∧ (u,compose (L.map D) u)∈domain (D a).center (D a).weight) ↔ _
        rw [and_iff_left hd,ht.2]⟩

section Ordered
variable [LinearOrder ι]

/-- Fixed global ordering ensures a filtered finite chart composition
has the SAME order as the smaller finite composition. -/
theorem filter_sort (s : Finset ι) (P : ι→Prop) [DecidablePred P] :
    (s.sort (·≤·)).filter (fun i=>decide (P i))=(s.filter P).sort (·≤·) := by
  have hn := (s.sort_nodup (·≤·)).filter (fun i=>decide (P i))
  have hp := (s.pairwise_sort (·≤·)).filter (fun i=>decide (P i))
  have hh := (List.toFinset_sort (·≤·) hn).mpr hp
  simpa only [List.toFinset_filter,Finset.sort_toFinset,decide_eq_true_eq] using hh.symm

def orderedData (D : ι→Data (E := E) (M := M)) (s : Finset ι) :
    List (Data (E := E) (M := M)) := (s.sort (·≤·)).map D

/-- If s contains EVERY active CLOSED support at the original base,
its actual composition and its entire validity predicate coincide
with the active-support composition. -/
theorem ordered_filter (D : ι→Data (E := E) (M := M)) (s : Finset ι)
    (u : TangentBundle IE M) :
    compose (orderedData D s) u=
      compose (orderedData D (s.filter (fun i=>u.proj∈tsupport (D i).weight))) u ∧
    (u∈valid (orderedData D s) ↔
      u∈valid (orderedData D (s.filter (fun i=>u.proj∈tsupport (D i).weight)))) := by
  have hh := filter_inactive D (s.sort (·≤·))
    (fun i=>u.proj∈tsupport (D i).weight) u (fun _ _ h=>h)
  rw [filter_sort s (fun i=>u.proj∈tsupport (D i).weight)] at hh
  exact hh

variable (D : ι→Data (E := E) (M := M))
  (hD : LocallyFinite (fun i=>tsupport (D i).weight))

def active (p : M) : Finset ι := (hD.point_finite p).toFinset

omit [IsManifold 𝓘(ℝ,E) ∞ M] [LinearOrder ι] in
@[simp] theorem mem_active (p : M) (i : ι) :
    i∈active D hD p ↔ p∈tsupport (D i).weight := Set.Finite.mem_toFinset _

def addition (u : TangentBundle IE M) : M :=
  compose (orderedData D (active D hD u.proj)) u

def validDomain : Set (TangentBundle IE M) :=
  {u | u∈valid (orderedData D (active D hD u.proj))}

omit [IsManifold 𝓘(ℝ,E) ∞ M] [LinearOrder ι] in
/-- A locally finite CLOSED-support family has, near each p, no new
active indices outside the finite active set at p. Indices on support
boundaries remain in that fixed finite set. -/
theorem active_local_subset (p : M) :
    ∀ᶠ q in 𝓝 p,active D hD q⊆active D hD p := by
  have hh := hD.iInter_compl_mem_nhds (fun i=>isClosed_tsupport (D i).weight) p
  filter_upwards [hh] with q hq
  intro i hi
  rw [mem_active] at hi ⊢
  by_contra hpi
  exact (mem_iInter₂.mp hq i hpi) hi

/-- Native local equality and domain equivalence with a single actual
finite ordered chart-shift construction. This is not just equality at
the zero section or a supplied smooth-germ assumption. -/
theorem locally_fixed_composition (u : TangentBundle IE M) :
    ∀ᶠ v in 𝓝 u,
      addition D hD v=compose (orderedData D (active D hD u.proj)) v ∧
      (v∈validDomain D hD ↔ v∈valid (orderedData D (active D hD u.proj))) := by
  have hp : Continuous (fun v : TangentBundle IE M=>v.proj) :=
    (Bundle.contMDiff_proj (IB := IE) (n := ∞) (TangentSpace IE)).continuous
  have hh := hp.continuousAt (active_local_subset D hD u.proj)
  filter_upwards [hh] with v hv
  have hf : (active D hD u.proj).filter (fun i=>v.proj∈tsupport (D i).weight)=
      active D hD v.proj := by
    ext i
    simp only [Finset.mem_filter,mem_active]
    exact ⟨And.right,fun hi=>⟨(mem_active D hD u.proj i).mp
      (hv ((mem_active D hD v.proj i).mpr hi)),hi⟩⟩
  have hc := ordered_filter D (active D hD u.proj) v
  rw [hf] at hc
  exact ⟨hc.1.symm,hc.2.symm⟩

/-- The actual global locally finite composition has a genuine open
translation domain, containing the whole zero section. -/
theorem validDomain_open : IsOpen (validDomain D hD) := by
  rw [isOpen_iff_mem_nhds]
  intro u hu
  have hc := locally_fixed_composition D hD u
  have hv : u∈valid (orderedData D (active D hD u.proj)) := hu
  have ho := (compose_open_and_smooth (orderedData D (active D hD u.proj))).1.mem_nhds hv
  filter_upwards [hc,ho] with v hcv hvv
  exact hcv.2.mpr hvv

theorem addition_smoothOn : ContMDiffOn IT IE ∞ (addition D hD) (validDomain D hD) := by
  intro u hu
  have hc := locally_fixed_composition D hD u
  have hv : u∈valid (orderedData D (active D hD u.proj)) := hu
  have hh := (compose_open_and_smooth (orderedData D (active D hD u.proj))).2.contMDiffAt
    ((compose_open_and_smooth (orderedData D (active D hD u.proj))).1.mem_nhds hv)
  exact (hh.congr_of_eventuallyEq (hc.mono (fun _ h=>h.1))).contMDiffWithinAt

theorem addition_zero (p : M) :
    addition D hD (⟨p,0⟩ : TangentBundle IE M)=p :=
  compose_zero _ p

theorem zero_mem_validDomain (p : M) :
    (⟨p,0⟩ : TangentBundle IE M)∈validDomain D hD :=
  valid_zero _ p

end Ordered
#print axioms filter_inactive
#print axioms filter_sort
#print axioms ordered_filter
#print axioms active_local_subset
#print axioms locally_fixed_composition
#print axioms validDomain_open
#print axioms addition_smoothOn
#print axioms addition_zero
#print axioms zero_mem_validDomain
end CannasHarness.Smooth.Ch09LocallyFiniteChartComposition
