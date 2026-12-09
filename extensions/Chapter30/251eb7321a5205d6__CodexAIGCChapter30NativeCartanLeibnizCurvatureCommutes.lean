import CannasHarness.CodexAIGCChapter30NativeCartanLeibnizManifold

/-! The actual descended curvature multiplication commutes with d.
The proof uses the genuine connection Leibniz rule twice and d²=0;
it does not assume a degree-two derivative axiom. -/

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1600000

noncomputable section

open scoped ContDiff Manifold Topology
open ContinuousLinearMap ContinuousAlternatingMap
open CannasHarness.Smooth

namespace CannasHarness.Smooth.Ch30CartanPrincipal

variable {E F M B : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
  [TopologicalSpace B] [ChartedSpace F B] [IsManifold 𝓘(ℝ,F) ∞ B]

omit [IsManifold 𝓘(ℝ,E) ∞ M] in
theorem nativeFormSmooth_zero {k : ℕ} : (0 : Form E M k).IsSmooth := by
  intro p
  rw [nativeInChart_zero]
  exact contDiffOn_const

omit [IsManifold 𝓘(ℝ,E) ∞ M] in
theorem nativeFormSmooth_add {k : ℕ} {α β : Form E M k} (hα : α.IsSmooth) (hβ : β.IsSmooth) :
    (α + β).IsSmooth := by
  intro p
  rw [nativeInChart_add]
  exact (hα p).add (hβ p)

omit [IsManifold 𝓘(ℝ,E) ∞ M] in
theorem nativeFormSmooth_smul {k : ℕ} (r : ℝ) {α : Form E M k} (hα : α.IsSmooth) :
    (r • α).IsSmooth := by
  intro p
  rw [nativeInChart_smul]
  exact (hα p).const_smul r

omit [IsManifold 𝓘(ℝ,E) ∞ M] in
/-- The genuine submodule of real smooth differential forms. -/
def nativeSmoothForms (k : ℕ) : Submodule ℝ (Form E M k) where
  carrier := {α | α.IsSmooth}
  zero_mem' := nativeFormSmooth_zero
  add_mem' := nativeFormSmooth_add
  smul_mem' := fun r _ h => nativeFormSmooth_smul r h

/-- Actual exterior derivative on the smooth submodules. -/
def nativeSmoothD (k : ℕ) : nativeSmoothForms (E := E) (M := M) k →ₗ[ℝ]
    nativeSmoothForms (E := E) (M := M) (k+1) where
  toFun α := ⟨α.val.exteriorDerivative, nativeExteriorDerivative_isSmooth α.val α.property⟩
  map_add' α β := Subtype.ext (nativeExteriorDerivative_add α.val β.val α.property β.property)
  map_smul' r α := Subtype.ext (nativeExteriorDerivative_smul r α.val)

omit [IsManifold 𝓘(ℝ,E) ∞ M] in
private theorem nativeWedgeOne_zero {k : ℕ} (θ : Form E M 1) :
    nativeWedgeOne θ (0 : Form E M k) = 0 := by
  funext p
  apply ContinuousAlternatingMap.ext
  intro v
  let A : NativeAlt E 1 := θ p
  change wedgeCovector (nativeOneCovector A) (0 : NativeAlt E k) v = 0
  simp [wedgeCovector_apply]

omit [IsManifold 𝓘(ℝ,E) ∞ M] in
private theorem formWedgeTwo_right_add {k : ℕ} (Ω : Form E M 2) (α β : Form E M k) :
    formWedgeTwo Ω (α+β) = formWedgeTwo Ω α + formWedgeTwo Ω β := by
  funext p
  apply ContinuousAlternatingMap.ext
  intro v
  let A : NativeAlt E 2 := Ω p
  let U : NativeAlt E k := α p
  let V : NativeAlt E k := β p
  change wedgeTwo A (U+V) v = wedgeTwo A U v + wedgeTwo A V v
  simp only [wedgeTwo_apply, ContinuousAlternatingMap.add_apply, mul_add, Finset.sum_add_distrib]

omit [IsManifold 𝓘(ℝ,E) ∞ M] in
private theorem formWedgeTwo_right_smul {k : ℕ} (r : ℝ) (Ω : Form E M 2) (α : Form E M k) :
    formWedgeTwo Ω (r • α) = r • formWedgeTwo Ω α := by
  funext p
  apply ContinuousAlternatingMap.ext
  intro v
  let A : NativeAlt E 2 := Ω p
  let U : NativeAlt E k := α p
  change wedgeTwo A (r • U) v = r * wedgeTwo A U v
  simp only [wedgeTwo_apply, ContinuousAlternatingMap.smul_apply, smul_eq_mul]
  simp only [mul_left_comm _ r _, ← Finset.mul_sum]

omit [IsManifold 𝓘(ℝ,E) ∞ M] in
/-- Left multiplication by an actual smooth two-form in each grade. -/
def nativeSmoothWedgeTwo {k : ℕ} (Ω : nativeSmoothForms (E := E) (M := M) 2) :
    nativeSmoothForms (E := E) (M := M) k →ₗ[ℝ]
      nativeSmoothForms (E := E) (M := M) (k+2) where
  toFun β := ⟨formWedgeTwo Ω.val β.val, nativeWedgeTwo_isSmooth Ω.val β.val Ω.property β.property⟩
  map_add' α β := Subtype.ext (formWedgeTwo_right_add Ω.val α.val β.val)
  map_smul' r β := Subtype.ext (formWedgeTwo_right_smul r Ω.val β.val)

/-- Exact connection identity d(dθ∧β)=dθ∧dβ, in any degree, with
the genuine smooth exterior derivative. -/
theorem nativeConnectionCurvatureWedge_d {k : ℕ} (θ : Form E M 1) (sθ : θ.IsSmooth)
    (β : Form E M k) (sβ : β.IsSmooth) :
    (formWedgeTwo θ.exteriorDerivative β).exteriorDerivative =
      formWedgeTwo θ.exteriorDerivative β.exteriorDerivative := by
  have h₁ := nativeWedgeOne_exteriorDerivative θ β sθ sβ
  have h₂ := nativeWedgeOne_exteriorDerivative θ β.exteriorDerivative sθ
    (nativeExteriorDerivative_isSmooth β sβ)
  have h₀ : formWedgeTwo θ.exteriorDerivative β =
      (nativeWedgeOne θ β).exteriorDerivative + nativeWedgeOne θ β.exteriorDerivative :=
    (eq_sub_iff_add_eq.mp h₁).symm
  rw [h₀, nativeExteriorDerivative_add _ _
      (nativeExteriorDerivative_isSmooth _ (nativeWedgeOne_isSmooth θ β sθ sβ))
      (nativeWedgeOne_isSmooth θ _ sθ (nativeExteriorDerivative_isSmooth β sβ)),
    nativeExteriorDerivative_squared _ (nativeWedgeOne_isSmooth θ β sθ sβ),
    zero_add, h₂, nativeExteriorDerivative_squared β sβ, nativeWedgeOne_zero, sub_zero]

variable {a : NativeCircleAction E M}

/-- Multiplication by the actual base curvature is a degree-two
cochain operation, proved on the named base's actual smooth forms. -/
theorem nativeDescendedCurvatureWedge_d {k : ℕ} (P : NativeCircleProjection (F := F) a B)
    (H : P.SectionsSmoothOnOpen) (θ : NativeCircleConnection a)
    (β : Form F B k) (sβ : β.IsSmooth) :
    (formWedgeTwo (P.descendedCurvature θ) β).exteriorDerivative =
      formWedgeTwo (P.descendedCurvature θ) β.exteriorDerivative := by
  have hs := P.descendedCurvature_isSmooth H θ
  apply P.pullback_injective
  change Form.pullback (E := E) P.proj (formWedgeTwo (P.descendedCurvature θ) β).exteriorDerivative =
    Form.pullback (E := E) P.proj (formWedgeTwo (P.descendedCurvature θ) β.exteriorDerivative)
  rw [← nativeExteriorDerivative_pullback _ (nativeWedgeTwo_isSmooth _ _ hs sβ) P.smooth,
    ← formWedgeTwo_pullback, ← formWedgeTwo_pullback,
    P.pullback_descendedCurvature, ← nativeExteriorDerivative_pullback β sβ P.smooth]
  exact nativeConnectionCurvatureWedge_d θ.oneForm θ.smooth _
    (nativePullback_isSmooth β sβ P.smooth)

end CannasHarness.Smooth.Ch30CartanPrincipal
