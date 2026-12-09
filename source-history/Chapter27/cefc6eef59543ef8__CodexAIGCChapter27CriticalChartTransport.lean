import CannasHarness.CodexAIGCChapter27QuadraticDomainSection

set_option autoImplicit false
set_option warningAsError true
open Set TopologicalSpace

namespace CannasHarness.Smooth.Ch27QuadraticSlice

variable {E F P X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace P] [TopologicalSpace X]

/-- The transverse normal box, independently of its height. -/
def normalBox (rp rm : ℝ) : Set (E × F) := {p | ‖p.1‖ < rp ∧ ‖p.2‖ < rm}

omit [NormedSpace ℝ E] [NormedSpace ℝ F] in
theorem boxSlice_subset_normalBox (rp rm t : ℝ) :
    boxSlice (E := E) (F := F) rp rm t ⊆ normalBox rp rm :=
  fun _ h ↦ ⟨h.1,h.2.1⟩

/-- A supplied product chart with the actual ambient height in quadratic normal form. -/
structure CriticalChart (h : X → ℝ) (U : Opens X) (rp rm c : ℝ) where
  coord : (U : Set X) ≃ₜ P × (normalBox (E := E) (F := F) rp rm)
  height_eq : ∀ x : (U : Set X), h x = c + quadraticHeight (coord x).2.val

theorem CriticalChart.level_chart_pathConnected [PathConnectedSpace P]
    {h : X → ℝ} {U : Opens X} {rp rm c t : ℝ}
    (A : CriticalChart (E := E) (F := F) (P := P) h U rp rm c)
    (ht : t ∈ modelHeightDomain (E := E) (F := F) rp rm) (hrp : 0 < rp) (hrm : 0 < rm) :
    IsPathConnected {x : X | x ∈ U ∧ h x = c + t} := by
  let S := boxSlice (E := E) (F := F) rp rm t
  letI : PathConnectedSpace S := isPathConnected_iff_pathConnectedSpace.mp
    (boxSlice_pathConnected_on_heightDomain hrp hrm ht)
  letI : PathConnectedSpace (P × S) :=
    ⟨Nonempty.intro (Classical.choice (PathConnectedSpace.nonempty : Nonempty P),
      Classical.choice (PathConnectedSpace.nonempty : Nonempty S)),fun x y ↦
      ⟨(PathConnectedSpace.somePath x.1 y.1).prod
        (PathConnectedSpace.somePath x.2 y.2)⟩⟩
  let liftS : S → normalBox (E := E) (F := F) rp rm :=
    fun s ↦ ⟨s.val,boxSlice_subset_normalBox rp rm t s.property⟩
  have hl : Continuous liftS := continuous_subtype_val.subtype_mk _
  let φ : P × S → X := fun z ↦ (A.coord.symm (z.1, liftS z.2)).val
  have hc : Continuous φ := continuous_subtype_val.comp
    (A.coord.symm.continuous.comp (continuous_fst.prodMk (hl.comp continuous_snd)))
  have he : range φ = {x : X | x ∈ U ∧ h x = c + t} := by
    ext x
    constructor
    · rintro ⟨⟨p,s⟩,rfl⟩
      have hcoord : A.coord (A.coord.symm (p, liftS s)) = (p, liftS s) :=
        A.coord.apply_symm_apply _
      refine ⟨(A.coord.symm (p, liftS s)).property,?_⟩
      rw [A.height_eq (A.coord.symm (p,liftS s)), hcoord]
      exact congrArg (fun y : ℝ ↦ c + y) s.property.2.2
    · rintro ⟨hu,hh⟩
      let y : (U : Set X) := ⟨x,hu⟩
      let z := A.coord y
      have hq : quadraticHeight z.2.val = t := add_left_cancel ((A.height_eq y).symm.trans hh)
      let s : S := ⟨z.2.val,⟨z.2.property.1,z.2.property.2,hq⟩⟩
      refine ⟨(z.1,s),?_⟩
      change (A.coord.symm (z.1,liftS s)).val = x
      have hls : liftS s = z.2 := Subtype.ext rfl
      rw [hls,Prod.eta,A.coord.symm_apply_apply]
  rw [← he]
  exact isPathConnected_range hc

theorem CriticalChart.nonempty_level_iff [PathConnectedSpace P]
    {h : X → ℝ} {U : Opens X} {rp rm c t : ℝ}
    (A : CriticalChart (E := E) (F := F) (P := P) h U rp rm c)
    (he : Subsingleton E ∨ 1 < Module.rank ℝ E)
    (hf : Subsingleton F ∨ 1 < Module.rank ℝ F) (hrp : 0 < rp) (hrm : 0 < rm) :
    ({x : X | x ∈ U ∧ h x = c + t} : Set X).Nonempty ↔
      t ∈ modelHeightDomain (E := E) (F := F) rp rm := by
  refine ⟨?_,fun ht ↦ (A.level_chart_pathConnected ht hrp hrm).nonempty⟩
  rintro ⟨x,hu,hx⟩
  let y : (U : Set X) := ⟨x,hu⟩
  let z := A.coord y
  have hq : quadraticHeight z.2.val = t := add_left_cancel ((A.height_eq y).symm.trans hx)
  exact (boxSlice_heightDomain hrp hrm he hf).mp
    ⟨z.2.val,z.2.property.1,z.2.property.2,hq⟩

end CannasHarness.Smooth.Ch27QuadraticSlice
