import CannasHarness.Chapter05ActualBrownCyclicJordanBoundary

/-! The three actual chronologically ordered portions of the Brown
cycle: first crop, all true intermediate images, and final crop.
The true homeomorphism sends the first two portions together onto
the last two. This is a reparametrization of the same old Jordan
curve and does not insert or approximate any arc. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1000000
noncomputable section
namespace CannasHarness.Ch05ActualBrownThreeArcOrder
open Set Function Topology unitInterval
open Ch05LiteralStripPlaneExtension Ch05NativeTranslationArcAtPeriodicPoint
  Ch05FirstContactTranslationArc Ch05IteratedTranslationArcIncidence Ch05NativeFirstContactJordanLoop
  Ch05SimplePathCutAndJoin Ch05ActualBrownFirstCrop Ch05ActualBrownFinalCrop
  Ch05ActualBrownCyclicJordanBoundary Ch05NativeRadialArcStraightening

def middleArms {g : Plane ≃ₜ Plane} {p : Plane} (α : Path p (g p)) :
    (n : ℕ) → Path (orbitPoint g p 1) (orbitPoint g p (n+2))
  | 0 => orbitArc g α 1
  | n+1 => (middleArms α n).trans (orbitArc g α (n+2))

theorem middleArms_range {g : Plane ≃ₜ Plane} {p : Plane} (α : Path p (g p))
    (n : ℕ) (x : Plane) :
    x ∈ range (middleArms α n) ↔
      ∃ i : ℕ, 1 ≤ i ∧ i ≤ n+1 ∧ x ∈ range (orbitArc g α i) := by
  induction n with
  | zero =>
    change x ∈ range (orbitArc g α 1) ↔ _
    constructor
    · intro h; exact ⟨1,by omega,by omega,h⟩
    · rintro ⟨i,hi,hj,h⟩
      have he : i=1 := by omega
      exact he ▸ h
  | succ n ih =>
    change x ∈ range ((middleArms α n).trans (orbitArc g α (n+2))) ↔ _
    rw [Path.trans_range,Set.mem_union,ih]
    constructor
    · rintro (⟨i,hi,hj,h⟩ | h)
      · exact ⟨i,hi,by omega,h⟩
      · exact ⟨n+2,by omega,by omega,h⟩
    · rintro ⟨i,hi,hj,h⟩
      by_cases he : i=n+2
      · exact Or.inr (he ▸ h)
      · exact Or.inl ⟨i,hi,by omega,h⟩

theorem middleArms_injective {g : Plane ≃ₜ Plane} {m p : Plane} {α : Path p (g p)}
    (hα : TranslationArcAt m p α) (h2 : g (g p) ≠ p) (F : FirstArcContact g α)
    (n : ℕ) (hn : n+1 < F.iterate) : Injective (middleArms α n) := by
  induction n with
  | zero => exact orbitArc_injective g α hα.1 1
  | succ n ih =>
    change Injective ((middleArms α n).trans (orbitArc g α (n+2)))
    apply trans_simple_arc _ _ (ih (by omega)) (orbitArc_injective g α hα.1 _)
    rintro x ⟨hx,hy⟩
    obtain ⟨i,hi,hj,h⟩ := (middleArms_range α n x).mp hx
    by_cases he : i=n+1
    · subst i
      have hp : x ∈ range (orbitArc g α (n+1)) ∩ range (orbitArc g α (n+1+1)) := ⟨h,hy⟩
      rwa [orbitArc_adjacent_inter_eq hα h2] at hp
    · exact False.elim (Set.disjoint_left.mp
        (orbitArc_before_return_disjoint F (i := i) (j := n+2) (by omega) (by omega)) h hy)

def trueFirst {g : Plane ≃ₜ Plane} {p : Plane} {α : Path p (g p)}
    {F : FirstArcContact g α} (B : FirstBrownCrop F) : Path B.croppedPoint (g p) :=
  (initialCut F B.cut B.cut_hits).cast B.cut_hits rfl

def trueMiddle {g : Plane ≃ₜ Plane} {p : Plane} {α : Path p (g p)}
    (F : FirstArcContact g α) : Path (g p) (orbitPoint g p F.iterate) :=
  (middleArms α (F.iterate-2)).cast (by rw [orbitPoint,Function.iterate_one])
    (congrArg (orbitPoint g p) (by have h := F.iterate_ge_two;omega))

def trueTerminal {g : Plane ≃ₜ Plane} {p : Plane} {α : Path p (g p)}
    {F : FirstArcContact g α} (B : FirstBrownCrop F) : Path (orbitPoint g p F.iterate) B.croppedPoint :=
  (finalCut F).cast rfl B.cut_hits

theorem trueFirst_range {g : Plane ≃ₜ Plane} {p : Plane} {α : Path p (g p)}
    {F : FirstArcContact g α} (B : FirstBrownCrop F) : range (trueFirst B) = B.cropped :=
  cutPath_range_eq_exact_Icc α (unitInterval.le_one B.cut)

theorem trueTerminal_range {g : Plane ≃ₜ Plane} {p : Plane} {α : Path p (g p)}
    {F : FirstArcContact g α} (B : FirstBrownCrop F) : range (trueTerminal B) = finalOrbitPrefix F :=
  cutPath_range_eq_exact_Icc (orbitArc g α F.iterate) (unitInterval.nonneg F.entry)

theorem trueMiddle_range {g : Plane ≃ₜ Plane} {p : Plane} {α : Path p (g p)}
    (F : FirstArcContact g α) (x : Plane) :
    x ∈ range (trueMiddle F) ↔
      ∃ i : ℕ, 1 ≤ i ∧ i < F.iterate ∧ x ∈ range (orbitArc g α i) := by
  change x ∈ range (middleArms α (F.iterate-2)) ↔ _
  rw [middleArms_range]
  have h := F.iterate_ge_two
  exact exists_congr (fun i => and_congr_right (fun _ => and_congr_left (fun _ => by omega)))

theorem trueThreeArcs_ordered {g : Plane ≃ₜ Plane} {m p : Plane} {α : Path p (g p)}
    (hα : TranslationArcAt m p α) (h2 : g (g p) ≠ p) {F : FirstArcContact g α}
    (B : FirstBrownCrop F) :
    Injective (trueFirst B) ∧ Injective (trueMiddle F) ∧ Injective (trueTerminal B) ∧
      Injective ((trueFirst B).trans (trueMiddle F)) ∧
      Injective ((trueMiddle F).trans (trueTerminal B)) ∧
      InjOn (((trueFirst B).trans (trueMiddle F)).trans (trueTerminal B)) (Iio (1:I)) := by
  let N := F.iterate
  let P := trueFirst B
  let T := trueMiddle F
  let E := trueTerminal B
  have hN : 2 ≤ N := F.iterate_ge_two
  have hPi : Injective P := cutPath_injective α hα.1 B.cut_before_one
  have hTi : Injective T := middleArms_injective hα h2 F (N-2) (by omega)
  have hentry := firstContact_entry_pos hα h2 F
  have hEi : Injective E := cutPath_injective (orbitArc g α N)
    (orbitArc_injective g α hα.1 N) hentry
  have hPR : range P ⊆ range α := by
    rw [trueFirst_range];exact B.cropped_subset
  have hER : range E ⊆ range (orbitArc g α N) := by
    rw [trueTerminal_range];exact image_subset_range _ _
  have hPT : range P ∩ range T ⊆ {g p} := by
    rintro x ⟨hx,ht⟩
    obtain ⟨i,hi,hiN,hxi⟩ := (trueMiddle_range F x).mp ht
    by_cases he : i=1
    · subst i
      have h : x ∈ range α ∩ g '' range α := ⟨hPR hx,by
        rw [orbitArc_range,Function.iterate_one] at hxi;exact hxi⟩
      rwa [adjacent_arc_inter_eq_successor hα h2] at h
    · exact False.elim (Set.disjoint_left.mp
        (orbitArc_before_return_disjoint F (i:=0) (j:=i) (by omega) (by omega))
        (by simpa only [orbitArc_range,Function.iterate_zero,Set.image_id] using hPR hx) hxi)
  have hTE : range T ∩ range E ⊆ {orbitPoint g p N} := by
    rintro x ⟨ht,hx⟩
    obtain ⟨i,hi,hiN,hxi⟩ := (trueMiddle_range F x).mp ht
    by_cases he : i+1=N
    · have h : x ∈ range (orbitArc g α i) ∩ range (orbitArc g α (i+1)) := ⟨hxi,he.symm ▸ hER hx⟩
      rw [orbitArc_adjacent_inter_eq hα h2,he] at h
      exact h
    · exact False.elim (Set.disjoint_left.mp
        (orbitArc_before_return_disjoint F (i:=i) (j:=N) (by omega) (by omega)) hxi (hER hx))
  have hPE : range P ∩ range E ⊆ {B.croppedPoint} := by
    rintro x ⟨hx,he⟩
    have h := hPR hx
    rw [trueTerminal_range] at he
    obtain ⟨s,hs,hsx⟩ := he
    have h' : (g : Plane → Plane)^[N] (α s) ∈ range α := by rw [← orbitArc_apply g α N s,hsx];exact h
    have hs' : s=F.entry := le_antisymm hs.2 (le_of_not_gt (fun h => F.no_earlier_parameter s h h'))
    subst s
    exact hsx.symm.trans B.cut_hits.symm
  refine ⟨hPi,hTi,hEi,trans_simple_arc P T hPi hTi hPT,trans_simple_arc T E hTi hEi hTE,?_⟩
  apply trans_simple_loop (P.trans T) E (trans_simple_arc P T hPi hTi hPT) hEi
  rintro x ⟨h,he⟩
  rw [Path.trans_range,Set.mem_union] at h
  exact h.elim (fun hp => Or.inl (hPE ⟨hp,he⟩)) (fun ht => Or.inr (hTE ⟨ht,he⟩))

private theorem orbit_image_successor (h : Plane ≃ₜ Plane) (A : Set Plane) (i : ℕ) :
    h '' ((h : Plane → Plane)^[i] '' A) = (h : Plane → Plane)^[i+1] '' A := by
  rw [Set.image_image,Function.iterate_succ']
  rfl

theorem doubleModified_on_three_arcs {g : Plane ≃ₜ Plane} {p : Plane} {α : Path p (g p)}
    {F : FirstArcContact g α} {B : FirstBrownCrop F} (D : FinalBrownCrop B) :
    D.doubleModified '' range ((trueFirst B).trans (trueMiddle F)) =
      range ((trueMiddle F).trans (trueTerminal B)) := by
  let f := D.doubleModified
  let X : ℕ → Set Plane := fun i => (f : Plane → Plane)^[i] '' B.cropped
  have hN := F.iterate_ge_two
  have hm (x : Plane) : x ∈ range (trueMiddle F) ↔ ∃ i : ℕ, 1 ≤ i ∧ i < F.iterate ∧ x ∈ X i := by
    rw [trueMiddle_range]
    refine exists_congr (fun i => and_congr_right (fun hi => and_congr_right (fun hn => ?_)))
    change x ∈ range (orbitArc g α i) ↔ x ∈ (f : Plane → Plane)^[i] '' B.cropped
    rw [D.double_modified_retains_intermediate_images hi hn]
  have hp : range (trueFirst B) = X 0 := by
    rw [trueFirst_range]
    change B.cropped = (f : Plane → Plane)^[0] '' B.cropped
    rw [Function.iterate_zero,Set.image_id]
  have he : range (trueTerminal B) = X F.iterate := by
    rw [trueTerminal_range]
    exact D.double_modified_last_iterate_recropped.symm
  have hL (x : Plane) : x ∈ range ((trueFirst B).trans (trueMiddle F)) ↔
      ∃ i : ℕ, i < F.iterate ∧ x ∈ X i := by
    rw [Path.trans_range,Set.mem_union,hp,hm]
    constructor
    · rintro (h|⟨i,hi,hn,h⟩)
      · exact ⟨0,by omega,h⟩
      · exact ⟨i,hn,h⟩
    · rintro ⟨i,hi,h⟩
      by_cases h0 : i=0
      · exact Or.inl (h0 ▸ h)
      · exact Or.inr ⟨i,by omega,hi,h⟩
  have hR (x : Plane) : x ∈ range ((trueMiddle F).trans (trueTerminal B)) ↔
      ∃ i : ℕ, 1 ≤ i ∧ i ≤ F.iterate ∧ x ∈ X i := by
    rw [Path.trans_range,Set.mem_union,hm,he]
    constructor
    · rintro (⟨i,hi,hn,h⟩|h)
      · exact ⟨i,hi,by omega,h⟩
      · exact ⟨F.iterate,by omega,le_rfl,h⟩
    · rintro ⟨i,hi,hn,h⟩
      by_cases hN' : i=F.iterate
      · exact Or.inr (hN' ▸ h)
      · exact Or.inl ⟨i,hi,by omega,h⟩
  ext x
  rw [hR]
  constructor
  · rintro ⟨w,hw,rfl⟩
    obtain ⟨i,hi,hwi⟩ := (hL w).mp hw
    refine ⟨i+1,by omega,by omega,?_⟩
    change f w ∈ (f : Plane → Plane)^[i+1] '' B.cropped
    rw [← orbit_image_successor f B.cropped i]
    exact mem_image_of_mem f hwi
  · rintro ⟨i,hi,hn,h⟩
    have e : i-1+1=i := by omega
    change x ∈ (f : Plane → Plane)^[i] '' B.cropped at h
    rw [← e,← orbit_image_successor f B.cropped (i-1)] at h
    obtain ⟨w,hw,hwx⟩ := h
    exact ⟨w,(hL w).mpr ⟨i-1,by omega,hw⟩,hwx⟩

theorem doubleModified_terminal_start {g : Plane ≃ₜ Plane} {p : Plane} {α : Path p (g p)}
    {F : FirstArcContact g α} {B : FirstBrownCrop F} (D : FinalBrownCrop B) :
    D.doubleModified (orbitPoint g p F.iterate) = B.croppedPoint := by
  have hN := F.iterate_ge_two
  have e : F.iterate-1+1=F.iterate := by omega
  have hm : orbitPoint g p F.iterate ∈ range (orbitArc g α (F.iterate-1)) := by
    refine ⟨1,?_⟩
    rw [(orbitArc g α (F.iterate-1)).target,e]
  have hf : D.iso.family 1 (orbitPoint g p F.iterate) = orbitPoint g p F.iterate := by
    apply D.iso.fixed_off_open
    intro h
    exact Set.disjoint_left.mp D.avoids_intermediate h
      (mem_iUnion.mpr ⟨F.iterate-1,mem_iUnion.mpr ⟨Finset.mem_Ico.mpr ⟨by omega,by omega⟩,hm⟩⟩)
  have hi : (D.doubleModified : Plane → Plane)^[F.iterate] B.croppedPoint =
      orbitPoint g p F.iterate := by
    rw [D.double_modified_last_iterate_pointwise B.croppedPoint_mem,
      B.first_modified_iterate_croppedPoint (by omega) le_rfl]
    exact hf
  rw [← hi]
  exact ((Function.iterate_succ_apply' (D.doubleModified : Plane → Plane) F.iterate
    B.croppedPoint).symm.trans D.double_modified_closed_cut_endpoint)

#print axioms trueThreeArcs_ordered
#print axioms doubleModified_on_three_arcs
#print axioms doubleModified_terminal_start
end CannasHarness.Ch05ActualBrownThreeArcOrder
