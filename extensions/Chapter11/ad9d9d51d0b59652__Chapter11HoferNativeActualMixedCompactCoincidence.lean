import CannasHarness.Chapter11HoferNativeLemma19SingleRoundDisk

/-! Equality of two different maps on their compact source
sets. Neither a source-diagonal exclusion nor a no-triple
hypothesis is relevant to the original pair locus here. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6500000
noncomputable section
open Set Function Topology
open scoped Topology
namespace CannasHarness.Smooth.Ch11HoferNativeIntersection
open Ch11HoferEnergy Ch11HoferNativeDisk Ch11HoferNativeBubble
variable {X Y Z : Type*}

def nativeHoferActualMixedCoincidence (K : Set X) (L : Set Y) (f : X→Z) (g : Y→Z) : Set (X×Y) :=
  {p|p.1∈K ∧ p.2∈L ∧ f p.1=g p.2}

theorem native_hofer_mixed_coincidence_exact_common_image
    (K : Set X) (L : Set Y) (f : X→Z) (g : Y→Z) :
    (fun p : X×Y=>f p.1) '' nativeHoferActualMixedCoincidence K L f g=f '' K∩g '' L := by
  ext z
  constructor
  · rintro ⟨p,hp,rfl⟩
    exact ⟨⟨p.1,hp.1,rfl⟩,⟨p.2,hp.2.1,hp.2.2.symm⟩⟩
  · rintro ⟨⟨x,hx,hxz⟩,⟨y,hy,hyz⟩⟩
    exact ⟨(x,y),⟨hx,hy,hxz.trans hyz.symm⟩,hxz⟩

theorem native_hofer_actual_mixed_coincidence_and_common_values_compact
    [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z] [T2Space Z]
    {K : Set X} {L : Set Y} {f : X→Z} {g : Y→Z}
    (hK : IsCompact K) (hL : IsCompact L) (hf : ContinuousOn f K) (hg : ContinuousOn g L) :
    IsCompact (nativeHoferActualMixedCoincidence K L f g) ∧ IsCompact (f '' K∩g '' L) := by
  letI : CompactSpace K := isCompact_iff_compactSpace.mp hK
  letI : CompactSpace L := isCompact_iff_compactSpace.mp hL
  let F : K→Z := fun z=>f z.val
  let G : L→Z := fun z=>g z.val
  have hF : Continuous F := continuousOn_iff_continuous_restrict.mp hf
  have hG : Continuous G := continuousOn_iff_continuous_restrict.mp hg
  let A : Set (K×L) := {q|F q.1=G q.2}
  let j : K×L→X×Y := fun q=>(q.1.val,q.2.val)
  have hj : Continuous j :=
    (continuous_subtype_val.comp continuous_fst).prodMk (continuous_subtype_val.comp continuous_snd)
  have hA : IsCompact A := (isClosed_eq (hF.comp continuous_fst) (hG.comp continuous_snd)).isCompact
  have hEq : j '' A=nativeHoferActualMixedCoincidence K L f g := by
    ext p
    constructor
    · rintro ⟨q,hq,rfl⟩
      exact ⟨q.1.prop,q.2.prop,hq⟩
    · intro hp
      exact ⟨(⟨p.1,hp.1⟩,⟨p.2,hp.2.1⟩),hp.2.2,rfl⟩
  exact ⟨hEq ▸ hA.image hj,(hK.image_of_continuousOn hf).inter_right (hL.image_of_continuousOn hg).isClosed⟩

theorem native_hofer_actual_mixed_coincidence_finite_of_local_isolation
    [TopologicalSpace X] [TopologicalSpace Y]
    {K : Set X} {L : Set Y} {f : X→Z} {g : Y→Z}
    (hC : IsCompact (nativeHoferActualMixedCoincidence K L f g))
    (hIso : ∀ p∈nativeHoferActualMixedCoincidence K L f g,∃ U : Set (X×Y),
      IsOpen U ∧ p∈U ∧ ∀ q∈U,q∈nativeHoferActualMixedCoincidence K L f g→q=p) :
    (nativeHoferActualMixedCoincidence K L f g).Finite := by
  apply hC.finite
  rw [isDiscrete_iff_forall_exists_isOpen]
  intro p hp
  obtain ⟨U,hU,hpU,hOnly⟩ := hIso p hp
  refine ⟨U,hU,le_antisymm ?_ ?_⟩
  · intro q hq
    exact mem_singleton_iff.mpr (hOnly q hq.1 hq.2)
  · intro q hq
    rw [mem_singleton_iff.mp hq]
    exact ⟨hpU,hp⟩

theorem native_hofer_actual_mixed_round_collision_common_height_excludes_boundary
    {Y : Type*} {r s h : ℝ}
    {a b : CylinderModel→ℝ} {u v : CylinderModel→Y}
    (ha : ∀ p∈nativeRoundBoundary r,a p=h) (hb : ∀ q∈nativeRoundBoundary s,b q=h)
    (haInt : ∀ p∈nativeHoferRoundDisk r,a p<h) (hbInt : ∀ q∈nativeHoferRoundDisk s,b q<h)
    (hSep : Disjoint (u '' nativeRoundBoundary r) (v '' nativeRoundBoundary s)) :
    nativeHoferActualMixedCoincidence (nativeHoferRoundClosedDisk r) (nativeHoferRoundClosedDisk s)
      (fun p=>(a p,u p)) (fun q=>(b q,v q))⊆nativeHoferRoundDisk r×ˢnativeHoferRoundDisk s := by
  intro p hp
  have hL : p.1∈nativeHoferRoundDisk r ∨ p.1∈nativeRoundBoundary r := by
    rcases lt_or_eq_of_le (show nativeHoferRadiusSq p.1≤r^2 from hp.1) with h|h
    · exact Or.inl h
    · exact Or.inr h
  have hR : p.2∈nativeHoferRoundDisk s ∨ p.2∈nativeRoundBoundary s := by
    rcases lt_or_eq_of_le (show nativeHoferRadiusSq p.2≤s^2 from hp.2.1) with h|h
    · exact Or.inl h
    · exact Or.inr h
  have hHe : a p.1=b p.2 := congrArg Prod.fst hp.2.2
  have hYe : u p.1=v p.2 := congrArg Prod.snd hp.2.2
  rcases hL with hL|hL <;> rcases hR with hR|hR
  · exact ⟨hL,hR⟩
  · exact False.elim ((haInt _ hL).ne (hHe.trans (hb _ hR)))
  · exact False.elim ((hbInt _ hR).ne (hHe.symm.trans (ha _ hL)))
  · exact False.elim (Set.disjoint_left.mp hSep ⟨p.1,hL,rfl⟩ ⟨p.2,hR,hYe.symm⟩)

#print axioms native_hofer_mixed_coincidence_exact_common_image
#print axioms native_hofer_actual_mixed_coincidence_and_common_values_compact
#print axioms native_hofer_actual_mixed_coincidence_finite_of_local_isolation
#print axioms native_hofer_actual_mixed_round_collision_common_height_excludes_boundary
end CannasHarness.Smooth.Ch11HoferNativeIntersection
