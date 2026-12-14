import CannasHarness.Chapter30ActualBandLiteralPairTangentExact
import Mathlib.Geometry.Manifold.ContMDiff.Atlas

/-! The common quotient chart is the genuine native chartAt,
restricted to the given stock base. It is not a supplied atlas
or an independently selected chart on either leg. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 600000
set_option maxRecDepth 2048
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false

noncomputable section
namespace Cannas.ActualBookNearbyFree
open Set Function Topology TopologicalSpace
open scoped ContDiff Manifold

variable {X Q : Type*} [NormedAddCommGroup X]
  [TopologicalSpace Q] [ChartedSpace X Q]
local notation "IX" => 𝓘(ℝ,X)
variable (O : Opens Q) (q : O)

/-- Restrict the original centered native chart to the same true
stock base O, with its literal restriction domains. -/
def bookActualPairCommonQuotientChart : OpenPartialHomeomorph Q X :=
  (chartAt X q.val).restrOpen O O.isOpen

def bookActualPairCommonQuotientSource : Opens Q :=
  ⟨(bookActualPairCommonQuotientChart (X:=X) O q).source,(bookActualPairCommonQuotientChart (X:=X) O q).open_source⟩

def bookActualPairCommonQuotientTarget : Opens X :=
  ⟨(bookActualPairCommonQuotientChart (X:=X) O q).target,(bookActualPairCommonQuotientChart (X:=X) O q).open_target⟩

/-- Both sets are exact: the target is the original chart target
whose genuine inverse first returns to the original stock base. -/
theorem book_actual_pair_common_quotient_chart_domains :
    (bookActualPairCommonQuotientSource (X:=X) O q : Set Q) = (chartAt X q.val).source ∩ O ∧
    (bookActualPairCommonQuotientTarget (X:=X) O q : Set X) =
      (chartAt X q.val).target ∩ ((chartAt X q.val).symm ⁻¹' O) :=
  ⟨rfl,rfl⟩

theorem book_actual_pair_common_quotient_center_mem :
    q.val ∈ bookActualPairCommonQuotientSource (X:=X) O q :=
  ⟨mem_chart_source X q.val,q.property⟩

theorem book_actual_pair_common_quotient_source_le :
    bookActualPairCommonQuotientSource (X:=X) O q ≤ O := fun _ h => h.2

variable [NormedSpace ℝ X]

/-- Native smooth inverse maps on exactly those two open sets.
Only the original quotient's manifold condition is used. -/
def bookActualPairCommonQuotientDiffeomorph [IsManifold IX ∞ Q] :
    Diffeomorph IX IX (bookActualPairCommonQuotientSource (X:=X) O q)
      (bookActualPairCommonQuotientTarget (X:=X) O q) ∞ := by
  let d := bookActualPairCommonQuotientChart (X:=X) O q
  let S := bookActualPairCommonQuotientSource (X:=X) O q
  let T := bookActualPairCommonQuotientTarget (X:=X) O q
  let e : S ≃ T := d.toHomeomorphSourceTarget.toEquiv
  have hf₀ : ContMDiffOn IX IX ∞ d d.source :=
    (contMDiffOn_chart (I:=IX) (n:=∞) (x:=q.val)).mono fun _ h => h.1
  have hb₀ : ContMDiffOn IX IX ∞ d.symm d.target :=
    (contMDiffOn_chart_symm (I:=IX) (n:=∞) (x:=q.val)).mono fun _ h => h.1
  have hf : ContMDiff IX IX ∞ ((Subtype.val : T → X) ∘ e) := by
    intro z
    exact (contMDiffAt_subtype_iff (U:=S) (x:=z)).mpr
      ((hf₀ z.val z.property).contMDiffAt (d.open_source.mem_nhds z.property))
  have hb : ContMDiff IX IX ∞ ((Subtype.val : S → Q) ∘ e.symm) := by
    intro z
    exact (contMDiffAt_subtype_iff (U:=T) (x:=z)).mpr
      ((hb₀ z.val z.property).contMDiffAt (d.open_target.mem_nhds z.property))
  exact ⟨e,(ContMDiff.subtypeVal_comp_iff T e).mp hf,
    (ContMDiff.subtypeVal_comp_iff S e.symm).mp hb⟩

theorem book_actual_pair_common_quotient_diffeomorph_forward [IsManifold IX ∞ Q]
    (u : bookActualPairCommonQuotientSource (X:=X) O q) :
    (bookActualPairCommonQuotientDiffeomorph (X:=X) O q u).val = chartAt X q.val u.val := rfl

theorem book_actual_pair_common_quotient_diffeomorph_inverse [IsManifold IX ∞ Q]
    (x : bookActualPairCommonQuotientTarget (X:=X) O q) :
    ((bookActualPairCommonQuotientDiffeomorph (X:=X) O q).symm x).val = (chartAt X q.val).symm x.val := rfl

end Cannas.ActualBookNearbyFree
