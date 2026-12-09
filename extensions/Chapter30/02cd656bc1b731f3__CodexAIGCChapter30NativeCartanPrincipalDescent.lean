import CannasHarness.CodexAIGCChapter30NativeCartanPrincipalConnection

/-! Homework 23(2c), basic forms and actual pullback. The principal
projection is specified by its real fibers, radian derivative kernel and
smooth local sections. This module initially concerns the tensor descent. -/

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1500000

noncomputable section

open scoped ContDiff Manifold Topology
open Set Filter ContinuousAlternatingMap
open CannasHarness.Smooth

namespace CannasHarness.Smooth.Ch30CartanPrincipal

variable {E F M B : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [TopologicalSpace M] [ChartedSpace E M] [TopologicalSpace B] [ChartedSpace F B]

/-- A given native smooth circle projection with principal local section data.
The one-dimensional kernel hypothesis identifies the actual tangent to each fiber. -/
structure NativeCircleProjection (a : NativeCircleAction E M) (B : Type*)
    [TopologicalSpace B] [ChartedSpace F B] where
  proj : M → B
  smooth : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,F) ∞ proj
  sameFiber : ∀ p q, proj p = proj q ↔ ∃ g : Circle, a.act g p = q
  vertical : ∀ p, (mfderiv 𝓘(ℝ,E) 𝓘(ℝ,F) proj p : E →L[ℝ] F) (a.generator p) = 0
  kernel : ∀ p (v : E), (mfderiv 𝓘(ℝ,E) 𝓘(ℝ,F) proj p : E →L[ℝ] F) v = 0 →
    ∃ c : ℝ, v = c • a.generator p
  sectionAt : B → B → M
  sectionSmoothAt : ∀ b, ContMDiffAt 𝓘(ℝ,F) 𝓘(ℝ,E) ∞ (sectionAt b) b
  sectionInverse : ∀ b, proj ∘ sectionAt b =ᶠ[𝓝 b] id

namespace NativeCircleProjection

variable {a : NativeCircleAction E M} (P : NativeCircleProjection (F := F) a B)

def projD (p : M) : E →L[ℝ] F := mfderiv 𝓘(ℝ,E) 𝓘(ℝ,F) P.proj p
def liftD (b : B) : F →L[ℝ] E := mfderiv 𝓘(ℝ,F) 𝓘(ℝ,E) (P.sectionAt b) b

theorem section_point (b : B) : P.proj (P.sectionAt b b) = b :=
  (P.sectionInverse b).eq_of_nhds

theorem lift_rightInverse (b : B) (v : F) : P.projD (P.sectionAt b b) (P.liftD b v) = v := by
  have he := mfderiv_comp b ((P.smooth _).mdifferentiableAt (by simp))
    ((P.sectionSmoothAt b).mdifferentiableAt (by simp))
  rw [(P.sectionInverse b).mfderiv_eq (I := 𝓘(ℝ,F)) (I' := 𝓘(ℝ,F)),
    mfderiv_id] at he
  exact (congrArg (fun L : F →L[ℝ] F => L v) he).symm

theorem proj_translate (g : Circle) (p : M) : P.proj (a.act g p) = P.proj p :=
  ((P.sameFiber p (a.act g p)).2 ⟨g,rfl⟩).symm

theorem projD_translate (g : Circle) (p : M) (v : E) :
    P.projD (a.act g p) (a.translateD g p v) = P.projD p v := by
  have hcomp : P.proj ∘ a.act g = P.proj := funext (P.proj_translate g)
  have he := mfderiv_comp p ((P.smooth _).mdifferentiableAt (by simp))
    ((a.translate_smooth g p).mdifferentiableAt (by simp))
  rw [hcomp] at he
  exact (congrArg (fun L : E →L[ℝ] F => L v) he).symm

/-- Pullback is invariant and horizontal for the literal action and projection. -/
theorem pullback_basic {k : ℕ} (α : Form F B k) :
    a.Invariant (Form.pullback (E := E) P.proj α) ∧
    a.Horizontal (Form.pullback (E := E) P.proj α) := by
  constructor
  · intro g
    funext p
    apply ContinuousAlternatingMap.ext
    intro v
    change α (P.proj (a.act g p)) (fun i => P.projD (a.act g p) (a.translateD g p (v i))) =
      α (P.proj p) (fun i => P.projD p (v i))
    have he : (fun i => P.projD (a.act g p) (a.translateD g p (v i))) =
        (fun i => P.projD p (v i)) := funext (fun i => P.projD_translate g p (v i))
    rw [he]
    exact congrArg (fun b : B => (show NativeAlt F k from α b) (fun i => P.projD p (v i)))
      (P.proj_translate g p)
  · intro p v i hi
    change α (P.proj p) (fun j => P.projD p (v j)) = 0
    apply (show NativeAlt F k from α (P.proj p)).map_coord_zero i
    rw [hi]
    exact P.vertical p

/-- The descended tensor is constructed using the selected local section
through each base point, and hence is defined on the actual base. -/
def descend {k : ℕ} (β : Form E M k) : Form F B k :=
  fun b => (show NativeAlt E k from β (P.sectionAt b b)).compContinuousLinearMap (P.liftD b)

/-- The descended form pulls back to every given basic tensor. -/
theorem pullback_descend {k : ℕ} (β : Form E M k) (hI : a.Invariant β) (hH : a.Horizontal β) :
    Form.pullback (E := E) P.proj (P.descend β) = β := by
  funext p
  apply ContinuousAlternatingMap.ext
  intro v₀
  let v : Fin k → E := v₀
  let b := P.proj p
  let s := P.sectionAt b b
  obtain ⟨g,hg⟩ := (P.sameFiber s p).1 (P.section_point b)
  have h := congrArg (fun σ : Form E M k => (show NativeAlt E k from σ s)
    (fun i => P.liftD b (P.projD p (v i)))) (hI g)
  change (show NativeAlt E k from β (a.act g s))
      (fun i => a.translateD g s (P.liftD b (P.projD p (v i)))) =
    (show NativeAlt E k from β s) (fun i => P.liftD b (P.projD p (v i))) at h
  change (show NativeAlt E k from β s) (fun i => P.liftD b (P.projD p (v i))) =
    (show NativeAlt E k from β p) v
  rw [← h]
  have hLift (i : Fin k) :
      P.projD (a.act g s) (a.translateD g s (P.liftD b (P.projD p (v i)))) =
        P.projD p (v i) := by
    rw [P.projD_translate]
    exact P.lift_rightInverse b _
  have h₁ (i : Fin k) :
      ∃ c : ℝ, a.translateD g s (P.liftD b (P.projD p (v i))) = v i + c • a.generator (a.act g s) := by
    have hh : P.projD (a.act g s) (a.translateD g s (P.liftD b (P.projD p (v i))) - v i) = 0 := by
      rw [map_sub, hLift, hg, sub_self]
    obtain ⟨c,hc⟩ := P.kernel _ _ hh
    exact ⟨c, (sub_eq_iff_eq_add.mp hc).trans (add_comm _ _)⟩
  exact (horizontal_congr_lifts _ _ (hH (a.act g s)) _ _ h₁).trans
    (congrArg (fun q : M => (show NativeAlt E k from β q) v) hg)

theorem descend_pullback {k : ℕ} (α : Form F B k) :
    P.descend (Form.pullback (E := E) P.proj α) = α := by
  funext b
  apply ContinuousAlternatingMap.ext
  intro v
  change (show NativeAlt F k from α (P.proj (P.sectionAt b b)))
    (fun i => P.projD (P.sectionAt b b) (P.liftD b (v i))) = (show NativeAlt F k from α b) v
  simp_rw [P.lift_rightInverse]
  exact congrArg (fun q : B => (show NativeAlt F k from α q) v) (P.section_point b)

theorem pullback_injective {k : ℕ} :
    Function.Injective (fun α : Form F B k => Form.pullback (E := E) P.proj α) := by
  intro α β h
  exact (P.descend_pullback α).symm.trans ((congrArg P.descend h).trans (P.descend_pullback β))

theorem basic_iff_unique_pullback {k : ℕ} (β : Form E M k) :
    (a.Invariant β ∧ a.Horizontal β) ↔
      ∃! α : Form F B k, Form.pullback (E := E) P.proj α = β := by
  constructor
  · rintro ⟨hI,hH⟩
    refine ⟨P.descend β, P.pullback_descend β hI hH, fun α h => ?_⟩
    exact P.pullback_injective (h.trans (P.pullback_descend β hI hH).symm)
  · rintro ⟨α, rfl, _⟩
    exact P.pullback_basic α

/-- Pointwise principal connection splitting into the true pullbacks of
uniquely specified native tensors on the quotient. -/
theorem split_into_pullbacks (θ : NativeCircleConnection a) {k : ℕ}
    (β : Form E M (k+1)) (h : a.Invariant β) :
    let f := P.descend (θ.horizontalPart β)
    let g := P.descend (a.insert β)
    β = Form.pullback (E := E) P.proj f + θ.wedge (Form.pullback (E := E) P.proj g) := by
  dsimp only
  rw [P.pullback_descend _ (θ.horizontalPart_invariant β h) (θ.horizontalPart_isHorizontal β),
    P.pullback_descend _ (a.insert_invariant β h) (a.insert_horizontal β), θ.reconstruct]

/-- Actual uniqueness of the two descended components in connection coordinates. -/
theorem existsUnique_split_into_pullbacks (θ : NativeCircleConnection a) {k : ℕ}
    (β : Form E M (k+1)) (h : a.Invariant β) :
    ∃! pair : Form F B (k+1) × Form F B k,
      β = Form.pullback (E := E) P.proj pair.1 + θ.wedge (Form.pullback P.proj pair.2) := by
  let u := P.descend (θ.horizontalPart β)
  let v := P.descend (a.insert β)
  have hβ := P.split_into_pullbacks θ β h
  refine ⟨(u,v), hβ, ?_⟩
  rintro ⟨c,d⟩ hcd
  have he := hcd.symm.trans hβ
  change Form.pullback (E := E) P.proj c + θ.wedge (Form.pullback P.proj d) =
    Form.pullback (E := E) P.proj u + θ.wedge (Form.pullback P.proj v) at he
  have hget (f : Form F B (k+1)) (b : Form F B k) :
      a.insert (Form.pullback (E := E) P.proj f + θ.wedge (Form.pullback P.proj b)) =
        Form.pullback (E := E) P.proj b := by
    funext p
    have h₁ := (horizontal_succ_iff _ _).mp ((P.pullback_basic f).2 p)
    have h₂ := congrFun (θ.wedge_insert_horizontal _
        (P.pullback_basic b).2) p
    change ((show NativeAlt E (k+1) from Form.pullback P.proj f p) +
        (show NativeAlt E (k+1) from θ.wedge (Form.pullback P.proj b) p)).curryLeft
        (a.generator p) = (show NativeAlt E k from Form.pullback P.proj b p)
    change (show NativeAlt E (k+1) from θ.wedge (Form.pullback P.proj b) p).curryLeft
      (a.generator p) = _ at h₂
    rw [curryLeft_add, _root_.add_apply, h₁,h₂,zero_add]
  have hed := congrArg (a.insert (k := k)) he
  rw [hget, hget] at hed
  have hd : d = v := P.pullback_injective hed
  rw [hd] at he
  apply Prod.ext
  · exact P.pullback_injective (add_right_cancel he)
  · exact hd

end NativeCircleProjection

end CannasHarness.Smooth.Ch30CartanPrincipal
