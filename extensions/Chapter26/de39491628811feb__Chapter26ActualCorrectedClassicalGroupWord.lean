import CannasHarness.Chapter26ActualCompactPerfectGroupProduct
import CannasHarness.Chapter26ActualSUPrintedSemisimpleFactor
import CannasHarness.Chapter26ActualSOCorrectedSemisimpleFactor
import CannasHarness.Chapter26ActualSpPrintedSemisimpleFactor

/-! The corrected mixed finite product example at the level of the
actual original classical groups. Every leaf is the actual compact
smooth perfect group with its accepted topology and atlas. Every
branch is the true native Cartesian product, not an algebra-only
substitute. The author's inclusion of SO(2) remains a separate
refutation and is not stated as a theorem. -/

namespace CannasHarness.Smooth.Ch26LieGroupProduct

open scoped Matrix Matrix.Norms.Operator Quaternion Manifold ContDiff
open Ch26SpecialUnitary Ch26Orthogonal Ch26CompactSymplectic
noncomputable section
set_option backward.isDefEq.respectTransparency false

attribute [local instance] quaternionRealCoordTopology quaternionRealCoordT2Space
  quaternion_realCoordTopologicalRing quaternion_realCoordContinuousStar

private theorem three_of_smooth
    {E H G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] [TopologicalSpace G] [Group G] [ChartedSpace H G]
    (I : ModelWithCorners ℝ E H) [LieGroup I ∞ G] :
    LieGroup I (minSmoothness ℝ 3) G := by
  rw [minSmoothness_of_isRCLikeNormedField]
  exact LieGroup.of_le (n := ∞) (WithTop.coe_le_coe.mpr le_top)

private def nativeSUFactor (n : ℕ) (hn : 1 < n) : NativeCompactPerfectRealGroup := by
  letI : Nonempty (Fin n) := suPrintedSizeNonempty (n := Fin n) (by simpa using hn)
  let G := Matrix.specialUnitaryGroup (Fin n) ℂ
  let E := ActualSU (Fin n)
  let I := 𝓘(ℝ,E)
  letI : ChartedSpace E G := actualSUChosenNormalAtlas (Fin n)
  letI : LieGroup I ∞ G := actualSUChosenNativeLieGroup (n := Fin n)
  letI : LieGroup I (minSmoothness ℝ 3) G := three_of_smooth I
  letI : CompleteSpace E := actualSUSkewTraceModel_complete (n := Fin n)
  have h := actualSU_printed_semisimple_factor (n := Fin n) (by simpa using hn)
  exact {
    carrier := G
    vectorModel := E
    chartModel := E
    model := I
    compact := h.1
    perfect := h.2.2 }

private def nativeSOFactor (n : ℕ) (hn : 2 < n) : NativeCompactPerfectRealGroup := by
  let G := Matrix.specialOrthogonalGroup (Fin n) ℝ
  let E := ActualSkew (Fin n)
  let I := 𝓘(ℝ,E)
  letI : ChartedSpace E G := actualSOTranslatedCayleyAtlas (Fin n)
  letI : LieGroup I ∞ G := actualSO_native_lieGroup (n := Fin n)
  letI : LieGroup I (minSmoothness ℝ 3) G := three_of_smooth I
  letI : CompleteSpace E := actualSkew_complete (n := Fin n)
  have h := actualSO_corrected_semisimple_factor (n := Fin n) (by simpa using hn)
  exact {
    carrier := G
    vectorModel := E
    chartModel := E
    model := I
    compact := h.1
    perfect := h.2.2 }

private def nativeSpFactor (n : ℕ) (hn : 1 < n) : NativeCompactPerfectRealGroup := by
  let G := unitary (Matrix (Fin n) (Fin n) ℍ[ℝ])
  let E := (spRealSkewModel (Fin n) : Type)
  let I := 𝓘(ℝ,E)
  letI : ChartedSpace E G := actualSpTranslatedCayleyAtlas (Fin n)
  letI : LieGroup I ∞ G := actualSp_native_lieGroup (n := Fin n)
  letI : LieGroup I (minSmoothness ℝ 3) G := three_of_smooth I
  letI : CompleteSpace E := actualSpSkewCoordinateComplete (n := Fin n)
  have h := actualSp_printed_semisimple_factor (n := Fin n) (by simpa using hn)
  exact {
    carrier := G
    vectorModel := E
    chartModel := E
    model := I
    compact := h.1
    perfect := h.2.2 }

/-- Every nonempty finite nesting is allowed, with independently chosen
family and size at every leaf. Only the SO bound needs correcting. -/
inductive CorrectedClassicalGroupWord
  | su (n : ℕ) (size : 1 < n)
  | so (n : ℕ) (size : 2 < n)
  | sp (n : ℕ) (size : 1 < n)
  | prod (left right : CorrectedClassicalGroupWord)

def CorrectedClassicalGroupWord.actualCarrier : CorrectedClassicalGroupWord → Type
  | .su n _ => Matrix.specialUnitaryGroup (Fin n) ℂ
  | .so n _ => Matrix.specialOrthogonalGroup (Fin n) ℝ
  | .sp n _ => unitary (Matrix (Fin n) (Fin n) ℍ[ℝ])
  | .prod a b => a.actualCarrier × b.actualCarrier

/-- Actual compact smooth group and true intrinsic commutator span
for this arbitrary nonempty finite Cartesian product. -/
def CorrectedClassicalGroupWord.native : CorrectedClassicalGroupWord → NativeCompactPerfectRealGroup
  | .su n h => nativeSUFactor n h
  | .so n h => nativeSOFactor n h
  | .sp n h => nativeSpFactor n h
  | .prod a b => a.native.prod b.native

theorem CorrectedClassicalGroupWord.native_actualCarrier (w : CorrectedClassicalGroupWord) :
    w.native.carrier = w.actualCarrier := by
  induction w with
  | su => rfl
  | so => rfl
  | sp => rfl
  | prod a b ha hb =>
    change (a.native.prod b.native).carrier = (a.actualCarrier × b.actualCarrier)
    rw [NativeCompactPerfectRealGroup.prod_carrier,ha,hb]

#print axioms CorrectedClassicalGroupWord.native
#print axioms CorrectedClassicalGroupWord.native_actualCarrier

end
end CannasHarness.Smooth.Ch26LieGroupProduct
