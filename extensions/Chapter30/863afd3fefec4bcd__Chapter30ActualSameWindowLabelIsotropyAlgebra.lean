import CannasHarness.Chapter30ActualSameWindowIsotropyTripleCocycle

/-! Exact label torsors at two actual representatives. The two
differences belong to the true point stabilizers, which really
are conjugate by the actual translating element. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2600000
noncomputable section
open Set Function Topology TopologicalSpace
open scoped ContDiff Manifold
namespace CannasHarness.Smooth.Ch30ActualSameWindowLabelAmbiguity
open Ch30ActualLiteralSliceIsotropy

section Group
variable {H L : Type*} [Group H] [MulAction H L]
variable {u v : L} {h : H}

theorem actual_overlap_label_source_difference_iff (hh : h•u=v) (k : H) :
    k•u=v ↔ h⁻¹*k∈MulAction.stabilizer H u := by
  rw [MulAction.mem_stabilizer_iff,mul_smul]
  constructor
  · intro hk
    rw [hk,←hh,inv_smul_smul]
  · intro hk
    calc
      k•u=h•(h⁻¹•(k•u)) := (smul_inv_smul h _).symm
      _ = h•u := congrArg (fun y : L=>h•y) hk
      _ = v := hh

theorem actual_overlap_label_target_difference_iff (hh : h•u=v) (k : H) :
    k•u=v ↔ k*h⁻¹∈MulAction.stabilizer H v := by
  rw [MulAction.mem_stabilizer_iff,mul_smul,←hh,inv_smul_smul]

theorem actual_overlap_labels_are_source_coset (hh : h•u=v) :
    {k : H | k•u=v}=(fun a : H=>h*a) '' (MulAction.stabilizer H u : Set H) := by
  apply Set.ext
  intro k
  constructor
  · intro hk
    exact ⟨h⁻¹*k,(actual_overlap_label_source_difference_iff hh k).mp hk,by simp [←mul_assoc]⟩
  · rintro ⟨a,ha,rfl⟩
    exact (mul_smul h a u).trans ((congrArg (fun y : L=>h•y) (MulAction.mem_stabilizer_iff.mp ha)).trans hh)

theorem actual_overlap_labels_are_target_coset (hh : h•u=v) :
    {k : H | k•u=v}=(fun a : H=>a*h) '' (MulAction.stabilizer H v : Set H) := by
  apply Set.ext
  intro k
  constructor
  · intro hk
    exact ⟨k*h⁻¹,(actual_overlap_label_target_difference_iff hh k).mp hk,by simp [mul_assoc]⟩
  · rintro ⟨a,ha,rfl⟩
    exact (mul_smul a h u).trans ((congrArg (fun y : L=>a•y) hh).trans (MulAction.mem_stabilizer_iff.mp ha))

theorem actual_overlap_point_stabilizer_conjugate (hh : h•u=v) :
    MulAction.stabilizer H v=(MulAction.stabilizer H u).map (MulAut.conj h).toMonoidHom := by
  rw [←hh,MulAction.stabilizer_smul_eq_stabilizer_map_conj]

variable [TopologicalSpace L]

theorem actual_overlap_point_stabilizer_le_chart_center
    {x : L} (U : ActualFiniteIsotropyNeighborhood H x) (hv : v∈U.carrier) :
    MulAction.stabilizer H v ≤ MulAction.stabilizer H x := by
  intro a ha
  by_contra hn
  exact Set.disjoint_left.mp (U.disjoint_translate a hn)
    ⟨v,hv,MulAction.mem_stabilizer_iff.mp ha⟩ hv
end Group

section AmbientEmbedding
variable {G L : Type*} [Group G] (H : Subgroup G) [MulAction H L]
variable {u v : L} {h : H}

theorem actual_overlap_embedded_point_stabilizer_conjugate (hh : h•u=v) :
    (MulAction.stabilizer H v).map H.subtype=
      ((MulAction.stabilizer H u).map H.subtype).map (MulAut.conj (h:G)).toMonoidHom := by
  rw [actual_overlap_point_stabilizer_conjugate hh,Subgroup.map_map,Subgroup.map_map]
  have he : H.subtype.comp (MulAut.conj h).toMonoidHom =
      (MulAut.conj (h:G)).toMonoidHom.comp H.subtype := by
    ext a
    rfl
  rw [he]
end AmbientEmbedding

#print axioms actual_overlap_label_source_difference_iff
#print axioms actual_overlap_label_target_difference_iff
#print axioms actual_overlap_labels_are_source_coset
#print axioms actual_overlap_labels_are_target_coset
#print axioms actual_overlap_point_stabilizer_conjugate
#print axioms actual_overlap_point_stabilizer_le_chart_center
#print axioms actual_overlap_embedded_point_stabilizer_conjugate
end CannasHarness.Smooth.Ch30ActualSameWindowLabelAmbiguity
