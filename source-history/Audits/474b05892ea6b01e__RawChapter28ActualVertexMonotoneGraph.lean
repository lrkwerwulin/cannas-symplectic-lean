import CannasHarness.Chapter28ActualVertexMonotoneGraph

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
noncomputable section

open Set Function
open CannasHarness.Chapter28ActualVertexMonotoneCoordinates
open CannasHarness.Chapter28ActualVertexMonotoneGraph

theorem raw_same_readout_inward_coordinate {M E ι : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (μ : M → E) (hv : Convex ℝ (range μ))
    (p q : M) (B : Module.Basis ι ℝ E) (ρ : ℝ) (hρ : 0 < ρ)
    (hG : ∀ x : M, μ x-μ p ∈ Metric.ball (0 : E) ρ →
      ∀ i : ι, 0 ≤ B.repr (μ x-μ p) i) (i : ι) :
    0 ≤ B.repr (μ q-μ p) i := by
  have h : ActualInwardVertexGerm (range μ) (μ p) B := by
    refine ⟨ρ,hρ,?_⟩
    rintro y ⟨x,rfl⟩
    exact hG x
  exact actualVertex_inward_coordinates hv (mem_range_self p) (mem_range_self q) B h i

theorem raw_actual_marks_give_finite_same_range_edge_route {M E ι : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype ι]
    (μ : M → E) (hP : Convex ℝ (range μ))
    (V : Set E) (hV : V.Finite) (hAttained : ∀ v : V, ∃ x : M, μ x = v.val)
    (B : V → Module.Basis ι ℝ E)
    (hg : ∀ v : V, ∃ ρ : ℝ, 0 < ρ ∧ ∀ x : M, μ x-v.val ∈ Metric.ball (0 : E) ρ →
      ∀ i : ι, 0 ≤ (B v).repr (μ x-v.val) i)
    (he : ∀ (v : V) (i : ι), ∃ (w : V) (t : ℝ) (f : E →ₗ[ℝ] ℝ),
      0 < t ∧ w.val = v.val+t • B v i ∧ v.val ≠ w.val ∧
        (∀ x : M, 0 ≤ f (μ x-v.val)) ∧
        range μ ∩ {x | f (x-v.val) = 0} = segment ℝ v.val w.val)
    (p q : V) :
    ∃ θ : E →ₗ[ℝ] ℝ, (∀ x : M, μ x ≠ q.val → θ (μ x) < θ q.val) ∧
      Relation.ReflTransGen
        (fun v w : V => ActualExposedWholeEdge (range μ) v.val w.val ∧ θ v.val < θ w.val)
        p q := by
  have hvp : V ⊆ range μ := fun v hv => hAttained ⟨v,hv⟩
  have hG (v : V) : ActualInwardVertexGerm (range μ) v.val (B v) := by
    obtain ⟨ρ,hρ,h⟩ := hg v
    refine ⟨ρ,hρ,?_⟩
    rintro x ⟨y,rfl⟩
    exact h y
  have hE (v : V) (i : ι) : ∃ (w : V) (t : ℝ), 0 < t ∧
      w.val = v.val+t • B v i ∧ ActualExposedWholeEdge (range μ) v.val w.val := by
    obtain ⟨w,t,f,ht,hW,hN,hS,hEq⟩ := he v i
    refine ⟨w,t,ht,hW,hN,f,?_,hEq⟩
    rintro x ⟨y,rfl⟩
    exact hS y
  obtain ⟨θ,hExp,hR⟩ := actual_original_moment_mono_edge_route μ hP V hV hvp B hG hE p q
  exact ⟨θ,fun x => hExp (μ x) (mem_range_self x),hR⟩

theorem raw_explicit_whole_interval_edge :
    ActualExposedWholeEdge (Icc (0:ℝ) 1) 0 1 := by
  refine ⟨zero_ne_one,0,?_,?_⟩
  · intro x _
    simp
  · rw [segment_eq_Icc zero_le_one]
    ext x
    simp

theorem raw_proper_initial_interval_is_not_whole_edge :
    ¬ ActualExposedWholeEdge (Icc (0:ℝ) 1) 0 (1/2) := by
  rintro ⟨_,ℓ,_,he⟩
  have hm : (1/2:ℝ) ∈ Icc (0:ℝ) 1 ∩ {x | ℓ (x-0) = 0} := by
    rw [he]
    exact right_mem_segment ℝ 0 (1/2)
  have hz : ℓ (1/2) = 0 := by
    simpa only [mem_setOf_eq,sub_zero] using hm.2
  have hOne : ℓ (1:ℝ) = 0 := by
    calc
      ℓ (1:ℝ) = ℓ ((2:ℝ) • (1/2:ℝ)) := congrArg ℓ (by norm_num)
      _ = 0 := by rw [map_smul,hz,smul_zero]
  have hbad : (1:ℝ) ∈ Icc (0:ℝ) 1 ∩ {x | ℓ (x-0) = 0} := by
    exact ⟨⟨zero_le_one,le_rfl⟩,by simpa only [mem_setOf_eq,sub_zero] using hOne⟩
  rw [he,segment_eq_Icc (by norm_num : (0:ℝ) ≤ 1/2)] at hbad
  norm_num at hbad

#print axioms raw_same_readout_inward_coordinate
#print axioms raw_actual_marks_give_finite_same_range_edge_route
#print axioms raw_explicit_whole_interval_edge
#print axioms raw_proper_initial_interval_is_not_whole_edge
