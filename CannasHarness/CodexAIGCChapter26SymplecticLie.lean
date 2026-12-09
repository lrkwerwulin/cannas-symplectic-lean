import CannasHarness.CodexAIGCChapter26BracketChart
import Mathlib.Geometry.Manifold.VectorBundle.ContMDiffSection

/-! §26.1 PDF172:b006–008 and Corollary 18.4 PDF116:b013:
the actual native smooth symplectic fields form a real Lie algebra. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
open scoped ContDiff Manifold
namespace CannasHarness.Smooth.Ch26HamiltonianExact
open VectorField

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ,E) ∞ M]
local notation "IE" => 𝓘(ℝ,E)
local notation "S" => Cₛ^∞⟮IE; E, TangentSpace IE (M := M)⟯

def ch26SectionField (X : S) : SmoothVectorField E M :=
  ⟨X,X.contMDiff⟩

def ch26FieldSection (X : SmoothVectorField E M) : S :=
  ⟨X.atPoint,X.smooth⟩

private def chartClosedContraction (w : SymplecticForm E M) (p : M) :
    S →ₗ[ℝ] (E → E [⋀^Fin 1]→L[ℝ] ℝ) where
  toFun X := Form.inChart (Form.contract w.form X) p
  map_add' X Y := by
    funext z
    let q := (chartAt E p).symm z
    let W : E [⋀^Fin 2]→L[ℝ] ℝ := w.form q
    let L : E →L[ℝ] E := mfderiv IE IE (chartAt E p).symm z
    let U : E := X q
    let V : E := Y q
    change (W.curryLeft (U+V)).compContinuousLinearMap L =
      (W.curryLeft U).compContinuousLinearMap L + (W.curryLeft V).compContinuousLinearMap L
    let H : E →L[ℝ] E [⋀^Fin 1]→L[ℝ] ℝ := W.curryLeft
    change (H (U+V)).compContinuousLinearMap L = _
    rw [map_add]
    rfl
  map_smul' r X := by
    funext z
    let q := (chartAt E p).symm z
    let W : E [⋀^Fin 2]→L[ℝ] ℝ := w.form q
    let L : E →L[ℝ] E := mfderiv IE IE (chartAt E p).symm z
    let U : E := X q
    change (W.curryLeft (r • U)).compContinuousLinearMap L = r • (W.curryLeft U).compContinuousLinearMap L
    let H : E →L[ℝ] E [⋀^Fin 1]→L[ℝ] ℝ := W.curryLeft
    change (H (r • U)).compContinuousLinearMap L = _
    rw [map_smul]
    rfl

/-- The actual submodule of smooth tangent sections with closed contraction. -/
def ch26SymplecticSectionSubmodule (w : SymplecticForm E M) : Submodule ℝ S where
  carrier := {X | IsSymplecticVectorField w (ch26SectionField X)}
  zero_mem' := by
    intro p y hy
    change extDerivWithin (chartClosedContraction w p 0) (chartAt E p).target y = 0
    rw [map_zero]
    simp [extDerivWithin,← ContinuousAlternatingMap.alternatizeUncurryFinCLM_apply]
  add_mem' {X Y} hX hY := by
    intro p y hy
    change extDerivWithin (chartClosedContraction w p (X+Y)) (chartAt E p).target y = 0
    change IsSymplecticVectorField w (ch26SectionField X) at hX
    change IsSymplecticVectorField w (ch26SectionField Y) at hY
    let e := chartAt E p
    have hd : UniqueDiffWithinAt ℝ e.target y := e.open_target.uniqueDiffWithinAt hy
    have hs (Z : S) : DifferentiableWithinAt ℝ (chartClosedContraction w p Z) e.target y :=
      (smooth_actualSymplecticContraction w (ch26SectionField Z) p y hy).differentiableWithinAt (by simp)
    rw [map_add,extDerivWithin_add hd (hs X) (hs Y)]
    change extDerivWithin (Form.inChart (Form.contract w.form (ch26SectionField X).atPoint) p) e.target y +
      extDerivWithin (Form.inChart (Form.contract w.form (ch26SectionField Y).atPoint) p) e.target y = 0
    rw [hX p y hy,hY p y hy,add_zero]
  smul_mem' r X hX := by
    intro p y hy
    change extDerivWithin (chartClosedContraction w p (r • X)) (chartAt E p).target y = 0
    change IsSymplecticVectorField w (ch26SectionField X) at hX
    rw [map_smul,extDerivWithin_smul r _ ((chartAt E p).open_target.uniqueDiffWithinAt hy)]
    change r • extDerivWithin (Form.inChart (Form.contract w.form (ch26SectionField X).atPoint) p)
      (chartAt E p).target y = 0
    rw [hX p y hy,smul_zero]

/-- The existing harness carrier and the native smooth-section subtype
use precisely the same fields and the same closedness condition. -/
def ch26SymplecticSectionEquiv (w : SymplecticForm E M) :
    ch26SymplecticSectionSubmodule w ≃ SymplecticFields w where
  toFun X := ⟨ch26SectionField X.1,X.2⟩
  invFun X := ⟨ch26FieldSection X.1,X.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Bracket closure is a genuine result of the native Cartan identity. -/
def ch26SymplecticSectionBracket (w : SymplecticForm E M)
    (X Y : ch26SymplecticSectionSubmodule w) : ch26SymplecticSectionSubmodule w := by
  classical
  let X' := ch26SymplecticSectionEquiv w X
  let Y' := ch26SymplecticSectionEquiv w Y
  let h := ch26_bracketHamiltonian w X'.1 Y'.1 X'.2 Y'.2
  let Z := h.choose
  let Z' : HamiltonianFields w := ⟨Z,_,h.choose_spec.2⟩
  exact (ch26SymplecticSectionEquiv w).symm (HamiltonianFields.incl w Z')

theorem ch26SymplecticSectionBracket_apply (w : SymplecticForm E M)
    (X Y : ch26SymplecticSectionSubmodule w) (p : M) :
    (ch26SymplecticSectionBracket w X Y).1 p = mlieBracket IE X.1 Y.1 p := by
  exact (ch26_bracketHamiltonian w (ch26SectionField X.1) (ch26SectionField Y.1)
    X.2 Y.2).choose_spec.1 p

instance ch26NativeSymplecticLieRing (w : SymplecticForm E M) :
    LieRing (ch26SymplecticSectionSubmodule w) where
  toAddCommGroup := inferInstance
  bracket := ch26SymplecticSectionBracket w
  add_lie := by
    intro X Y Z
    apply Subtype.ext
    apply ContMDiffSection.ext
    intro p
    change (ch26SymplecticSectionBracket w (X+Y) Z).1 p =
      (ch26SymplecticSectionBracket w X Z).1 p + (ch26SymplecticSectionBracket w Y Z).1 p
    rw [ch26SymplecticSectionBracket_apply,ch26SymplecticSectionBracket_apply,
      ch26SymplecticSectionBracket_apply]
    exact mlieBracket_add_left (X.1.contMDiff.mdifferentiableAt (by simp))
      (Y.1.contMDiff.mdifferentiableAt (by simp))
  lie_add := by
    intro X Y Z
    apply Subtype.ext
    apply ContMDiffSection.ext
    intro p
    change (ch26SymplecticSectionBracket w X (Y+Z)).1 p =
      (ch26SymplecticSectionBracket w X Y).1 p + (ch26SymplecticSectionBracket w X Z).1 p
    rw [ch26SymplecticSectionBracket_apply,ch26SymplecticSectionBracket_apply,
      ch26SymplecticSectionBracket_apply]
    exact mlieBracket_add_right (Y.1.contMDiff.mdifferentiableAt (by simp))
      (Z.1.contMDiff.mdifferentiableAt (by simp))
  lie_self := by
    intro X
    apply Subtype.ext
    apply ContMDiffSection.ext
    intro p
    change (ch26SymplecticSectionBracket w X X).1 p = 0
    rw [ch26SymplecticSectionBracket_apply]
    rw [mlieBracket_self]
    rfl
  leibniz_lie := by
    intro X Y Z
    apply Subtype.ext
    apply ContMDiffSection.ext
    intro p
    change (ch26SymplecticSectionBracket w X (ch26SymplecticSectionBracket w Y Z)).1 p =
      (ch26SymplecticSectionBracket w (ch26SymplecticSectionBracket w X Y) Z).1 p +
        (ch26SymplecticSectionBracket w Y (ch26SymplecticSectionBracket w X Z)).1 p
    have h (A B : ch26SymplecticSectionSubmodule w) :
        ⇑(ch26SymplecticSectionBracket w A B).1 = mlieBracket IE A.1 B.1 :=
      funext (ch26SymplecticSectionBracket_apply w A B)
    rw [h,h,h,h,h,h]
    have hn : minSmoothness ℝ 2 ≤ ∞ := by
      rw [minSmoothness_of_isRCLikeNormedField]
      exact WithTop.coe_le_coe.mpr le_top
    letI ch26SymplJacobiRegularity : IsManifold IE (minSmoothness ℝ 3) M :=
      IsManifold.of_le (n := (∞ : WithTop ℕ∞)) (by
        rw [minSmoothness_of_isRCLikeNormedField]
        exact WithTop.coe_le_coe.mpr le_top)
    exact leibniz_identity_mlieBracket_apply ((X.1.contMDiff.of_le hn) p)
      ((Y.1.contMDiff.of_le hn) p) ((Z.1.contMDiff.of_le hn) p)

instance ch26NativeSymplecticLieAlgebra (w : SymplecticForm E M) :
    LieAlgebra ℝ (ch26SymplecticSectionSubmodule w) where
  toModule := inferInstance
  lie_smul := by
    intro r X Y
    apply Subtype.ext
    apply ContMDiffSection.ext
    intro p
    change (ch26SymplecticSectionBracket w X (r • Y)).1 p =
      r • (ch26SymplecticSectionBracket w X Y).1 p
    rw [ch26SymplecticSectionBracket_apply,ch26SymplecticSectionBracket_apply]
    exact mlieBracket_const_smul_right (Y.1.contMDiff.mdifferentiableAt (by simp))

#print axioms ch26SymplecticSectionEquiv
#print axioms ch26SymplecticSectionBracket_apply
#print axioms ch26NativeSymplecticLieRing
#print axioms ch26NativeSymplecticLieAlgebra
end CannasHarness.Smooth.Ch26HamiltonianExact
