import Mathlib.Topology.OpenPartialHomeomorph.Composition
import Mathlib.Data.Real.Basic

set_option autoImplicit false
noncomputable section
open Set

namespace CannasHarness.Topology.Ch27RelativeLevel

variable {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]

/-- Restrict an ambient coordinate change to a genuine level subtype. The
range coordinates are given by a homeomorphism onto the flattened level. -/
theorem relativeChart (e : OpenPartialHomeomorph X Y) (S : Set X) (T : Set Y)
    (j : Z ≃ₜ T) (p : S) (z : Z)
    (hS : ∀ x ∈ e.source, x ∈ S ↔ e x ∈ T) :
    ∃ c : OpenPartialHomeomorph S Z,
      c.source = Subtype.val ⁻¹' e.source ∧
      c.target = (fun y ↦ (j y : Y)) ⁻¹' e.target ∧
      (∀ x ∈ c.source, (j (c x) : Y) = e (x : X)) ∧
      ∀ y ∈ c.target, ((c.symm y : S) : X) = e.symm (j y : Y) := by
  classical
  let A : Set S := Subtype.val ⁻¹' e.source
  let B : Set Z := (fun y ↦ (j y : Y)) ⁻¹' e.target
  have fT (x : S) (hx : x ∈ A) : e (x : X) ∈ T := (hS x hx).mp x.prop
  have gS (y : Z) (hy : y ∈ B) : e.symm (j y : Y) ∈ S :=
    (hS _ (e.map_target hy)).mpr (by rw [e.right_inv hy]; exact (j y).prop)
  let f (x : S) : Z := if hx : x ∈ A then j.symm ⟨e x, fT x hx⟩ else z
  let g (y : Z) : S := if hy : y ∈ B then ⟨e.symm (j y : Y), gS y hy⟩ else p
  have hf (x : S) (hx : x ∈ A) : (j (f x) : Y) = e x := by
    simp only [f, dif_pos hx, j.apply_symm_apply]
  have hg (y : Z) (hy : y ∈ B) : (g y : X) = e.symm (j y : Y) := by
    simp only [g, dif_pos hy]
  have hfm (x : S) (hx : x ∈ A) : f x ∈ B := by
    change (j (f x) : Y) ∈ e.target
    rw [hf x hx]
    exact e.map_source hx
  have hgm (y : Z) (hy : y ∈ B) : g y ∈ A := by
    change (g y : X) ∈ e.source
    rw [hg y hy]
    exact e.map_target hy
  let c : OpenPartialHomeomorph S Z := {
    toFun := f
    invFun := g
    source := A
    target := B
    map_source' := hfm
    map_target' := hgm
    left_inv' := fun x hx ↦ Subtype.ext (by
      rw [hg _ (hfm x hx), hf _ hx]
      exact e.left_inv hx)
    right_inv' := fun y hy ↦ j.injective (Subtype.ext (by
      rw [hf _ (hgm y hy), hg _ hy]
      exact e.right_inv hy))
    open_source := e.open_source.preimage continuous_subtype_val
    open_target := e.open_target.preimage (continuous_subtype_val.comp j.continuous)
    continuousOn_toFun := by
      rw [continuousOn_iff_continuous_restrict]
      have he := e.continuousOn_toFun.comp
        (continuous_subtype_val.continuousOn : ContinuousOn (Subtype.val : S → X) A)
        (fun _ hx ↦ hx)
      have hc : Continuous (fun x : A ↦ e ((x : S) : X)) :=
        continuousOn_iff_continuous_restrict.mp he
      have hf' : Continuous (fun x : A ↦ j.symm ⟨e ((x : S) : X), fT x x.prop⟩) :=
        j.symm.continuous.comp (hc.subtype_mk _)
      convert hf' using 1
      funext x
      exact dif_pos x.prop
    continuousOn_invFun := by
      rw [continuousOn_iff_continuous_restrict]
      have he := e.continuousOn_invFun.comp
        ((continuous_subtype_val.comp j.continuous).continuousOn :
          ContinuousOn (fun y ↦ (j y : Y)) B) (fun _ hy ↦ hy)
      have hc : Continuous (fun y : B ↦ e.symm (j (y : Z) : Y)) :=
        continuousOn_iff_continuous_restrict.mp he
      have hg' : Continuous (fun y : B ↦
          (⟨e.symm (j (y : Z) : Y), gS y y.prop⟩ : S)) := hc.subtype_mk _
      convert hg' using 1
      funext y
      exact dif_pos y.prop }
  exact ⟨c, rfl, rfl, hf, hg⟩

/-- Combine the ambient chart, the level flattening, and the normal
coordinate change. This is a chart on the actual fiber, relatively open in
the full level set, not merely an injective parametrization of a subset. -/
theorem composedLevelChart {W V : Type*} [TopologicalSpace W]
    (κ : OpenPartialHomeomorph X Y) (e : OpenPartialHomeomorph Y Z)
    (T : Set Z) (j : W ≃ₜ T) (m : OpenPartialHomeomorph W W)
    (F : X → V) (H : X → ℝ) (p : X) (z : W)
    (hp : p ∈ κ.source) (he : κ p ∈ e.source)
    (heq : (j z : Z) = e (κ p))
    (hm : z ∈ m.source)
    (hlev : ∀ y ∈ e.source, F (κ.symm y) = F p ↔ e y ∈ T)
    (Q : W → ℝ)
    (hform : ∀ y ∈ m.source, (j y : Z) ∈ (κ.trans e).target →
      H (κ.symm (e.symm (j y : Z))) - H p = Q (m y)) :
    let S : Set X := {x | F x = F p}
    let pS : S := ⟨p, rfl⟩
    ∃ c : OpenPartialHomeomorph S W, pS ∈ c.source ∧ c pS = m z ∧
      ∀ x ∈ c.source, H x - H p = Q (c x) := by
  let S : Set X := {x | F x = F p}
  let pS : S := ⟨p, rfl⟩
  let d := κ.trans e
  have hS : ∀ x ∈ d.source, x ∈ S ↔ d x ∈ T := by
    intro x hx
    rw [OpenPartialHomeomorph.trans_source] at hx
    change F x = F p ↔ e (κ x) ∈ T
    have hh := hlev (κ x) hx.2
    rwa [κ.left_inv hx.1] at hh
  obtain ⟨b, hb, ht, hf, hg⟩ := relativeChart d S T j pS z hS
  have hpb : pS ∈ b.source := by
    rw [hb, OpenPartialHomeomorph.trans_source]
    exact ⟨hp, he⟩
  have hbz : b pS = z := j.injective (Subtype.ext ((hf _ hpb).trans heq.symm))
  let c := b.trans m
  have hpc : pS ∈ c.source := by
    rw [OpenPartialHomeomorph.trans_source]
    exact ⟨hpb, by simpa only [mem_preimage, hbz] using hm⟩
  refine ⟨c, hpc, congrArg m hbz, ?_⟩
  intro x hx
  have hx' : x ∈ b.source ∧ b x ∈ m.source := by
    rwa [OpenPartialHomeomorph.trans_source] at hx
  have hbt := b.map_source hx'.1
  have hdt : (j (b x) : Z) ∈ d.target := by
    rw [ht] at hbt
    exact hbt
  have hinv : (x : X) = κ.symm (e.symm (j (b x) : Z)) :=
    (congrArg Subtype.val (b.left_inv hx'.1)).symm.trans (hg _ hbt)
  change H (x : X) - H p = Q (m (b x))
  rw [hinv]
  exact hform _ hx'.2 hdt

end CannasHarness.Topology.Ch27RelativeLevel
