import CannasHarness.CodexAIGCChapter30NativeCartanLeibnizSmoothSplit
import CannasHarness.CodexAIGCChapter30NativeCartanLeibnizCurvatureCommutes

/-! Actual degreewise linear isomorphisms with the smooth invariant
forms, including the degree-zero case. -/

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1600000

noncomputable section

open scoped ContDiff Manifold
open Set Filter ContinuousAlternatingMap ContinuousLinearMap
open CannasHarness.Smooth

namespace CannasHarness.Smooth.Ch30CartanPrincipal

variable {E F M B : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
  [TopologicalSpace B] [ChartedSpace F B] [IsManifold 𝓘(ℝ,F) ∞ B]

omit [IsManifold 𝓘(ℝ,E) ∞ M] [IsManifold 𝓘(ℝ,F) ∞ B] in
def nativeTensorPullbackLinear {k : ℕ} (f : M → B) :
    Form F B k →ₗ[ℝ] Form E M k where
  toFun := Form.pullback f
  map_add' := formPullback_add f
  map_smul' r α := by
    funext p
    apply ContinuousAlternatingMap.ext
    intro v
    rfl

omit [IsManifold 𝓘(ℝ,E) ∞ M] in
def nativeTensorWedgeOneLinear {k : ℕ} (θ : Form E M 1) :
    Form E M k →ₗ[ℝ] Form E M (k+1) where
  toFun := nativeWedgeOne θ
  map_add' α β := by
    funext p
    apply ContinuousAlternatingMap.ext
    intro v
    let c : E →L[ℝ] ℝ := nativeOneCovector (θ p)
    let A : NativeAlt E k := α p
    let B : NativeAlt E k := β p
    change wedgeCovector c (A+B) v = wedgeCovector c A v + wedgeCovector c B v
    simp only [wedgeCovector_apply, ContinuousAlternatingMap.add_apply, mul_add, Finset.sum_add_distrib]
  map_smul' r α := by
    funext p
    apply ContinuousAlternatingMap.ext
    intro v
    let c : E →L[ℝ] ℝ := nativeOneCovector (θ p)
    let A : NativeAlt E k := α p
    change wedgeCovector c (r • A) v = r * wedgeCovector c A v
    simp only [wedgeCovector_apply, ContinuousAlternatingMap.smul_apply, smul_eq_mul]
    simp only [mul_left_comm _ r _, ← Finset.mul_sum]

variable {a : NativeCircleAction E M}

omit [IsManifold 𝓘(ℝ,E) ∞ M] in
/-- Actual smooth invariant forms, as a submodule of all real tensors. -/
def nativeInvariantSmoothForms (a : NativeCircleAction E M) (k : ℕ) : Submodule ℝ (Form E M k) where
  carrier := {α | α.IsSmooth ∧ a.Invariant α}
  zero_mem' := by
    refine ⟨nativeFormSmooth_zero, fun g => ?_⟩
    exact map_zero (nativeTensorPullbackLinear (E := E) (F := E) (a.act g))
  add_mem' := by
    intro α β hα hβ
    refine ⟨nativeFormSmooth_add hα.1 hβ.1, fun g => ?_⟩
    rw [formPullback_add, hα.2 g, hβ.2 g]
  smul_mem' := by
    intro r α hα
    refine ⟨nativeFormSmooth_smul r hα.1, fun g => ?_⟩
    exact (map_smul (nativeTensorPullbackLinear (E := E) (F := E) (a.act g)) r α).trans
      (congrArg (fun B : Form E M k => r • B) (hα.2 g))

variable (P : NativeCircleProjection (F := F) a B) (θ : NativeCircleConnection a)

/-- The geometric splitting map in positive form degree, as a linear
map between the actual smooth form modules. -/
def nativeSmoothSplitLinear (k : ℕ) :
    (nativeSmoothForms (E := F) (M := B) (k+1) × nativeSmoothForms (E := F) (M := B) k)
        →ₗ[ℝ] nativeInvariantSmoothForms a (k+1) :=
  let Pbl {j : ℕ} := (nativeTensorPullbackLinear (E := E) (F := F) (k := j) P.proj)
  let W := nativeTensorWedgeOneLinear (k := k) θ.oneForm
  let iL := (nativeSmoothForms (E := F) (M := B) (k+1)).subtype
  let iR := (nativeSmoothForms (E := F) (M := B) k).subtype
  ((Pbl.comp iL).comp (LinearMap.fst _ _ _) +
    ((W.comp Pbl).comp iR).comp (LinearMap.snd _ _ _)).codRestrict _
    (fun z => by
      have hL := nativePullback_isSmooth z.1.val z.1.property P.smooth
      have hR := nativePullback_isSmooth z.2.val z.2.property P.smooth
      refine ⟨nativeFormSmooth_add hL (nativeWedgeOne_isSmooth θ.oneForm _ θ.smooth hR), ?_⟩
      intro g
      change Form.pullback (E := E) (a.act g)
        (Form.pullback (E := E) P.proj z.1.val + θ.wedge (Form.pullback P.proj z.2.val)) =
        Form.pullback (E := E) P.proj z.1.val + θ.wedge (Form.pullback P.proj z.2.val)
      rw [formPullback_add, (P.pullback_basic z.1.val).1 g,
        θ.wedge_invariant _ (P.pullback_basic z.2.val).1 g])

theorem nativeSmoothSplitLinear_apply (k : ℕ)
    (u : nativeSmoothForms (E := F) (M := B) (k+1))
    (v : nativeSmoothForms (E := F) (M := B) k) :
    (nativeSmoothSplitLinear P θ k (u,v)).val =
      Form.pullback (E := E) P.proj u.val + θ.wedge (Form.pullback P.proj v.val) := rfl

/-- Actual degreewise linear equivalence; no separate section uniqueness
or smoothness assumptions are hidden in the isomorphism. -/
def nativeSmoothSplitEquiv (H : P.SectionsSmoothOnOpen) (k : ℕ) :
    (nativeSmoothForms (E := F) (M := B) (k+1) × nativeSmoothForms (E := F) (M := B) k)
        ≃ₗ[ℝ] nativeInvariantSmoothForms a (k+1) := by
  apply LinearEquiv.ofBijective (nativeSmoothSplitLinear P θ k)
  constructor
  · intro u v huv
    have he := congrArg Subtype.val huv
    obtain ⟨z,hz,hu⟩ := P.existsUnique_split_into_pullbacks θ _
      (nativeSmoothSplitLinear P θ k u).property.2
    have hu' : (u.1.val,u.2.val) = z := hu _ rfl
    have hv' : (v.1.val,v.2.val) = z := hu _ he
    have h := hu'.trans hv'.symm
    exact Prod.ext (Subtype.ext (congrArg Prod.fst h)) (Subtype.ext (congrArg Prod.snd h))
  · intro β
    obtain ⟨z,⟨h₁,h₂,hz⟩, _⟩ := nativeSmoothSplit_into_pullbacks P H θ β.val β.property.1 β.property.2
    refine ⟨(⟨z.1,h₁⟩,⟨z.2,h₂⟩), Subtype.ext ?_⟩
    exact hz.symm

/-- On degree zero the only component is the actual pullback. -/
def nativeSmoothSplitZeroEquiv (H : P.SectionsSmoothOnOpen) :
    nativeSmoothForms (E := F) (M := B) 0 ≃ₗ[ℝ] nativeInvariantSmoothForms a 0 := by
  let L : nativeSmoothForms (E := F) (M := B) 0 →ₗ[ℝ] nativeInvariantSmoothForms a 0 :=
    ((nativeTensorPullbackLinear (E := E) (F := F) P.proj).comp
      (nativeSmoothForms (E := F) (M := B) 0).subtype).codRestrict _
      (fun u => ⟨nativePullback_isSmooth u.val u.property P.smooth, (P.pullback_basic u.val).1⟩)
  apply LinearEquiv.ofBijective L
  constructor
  · intro x y h
    exact Subtype.ext (P.pullback_injective (congrArg Subtype.val h))
  · intro β
    have HH : a.Horizontal β.val := fun _ _ i => i.elim0
    exact ⟨⟨P.descend β.val, P.descend_isSmooth H β.val β.property.1 β.property.2 HH⟩,
      Subtype.ext (P.pullback_descend β.val β.property.2 HH)⟩

end CannasHarness.Smooth.Ch30CartanPrincipal
