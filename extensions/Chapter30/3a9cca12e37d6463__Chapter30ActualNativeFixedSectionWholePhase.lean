import CannasHarness.Chapter30ActualNativeCenteredOrbitPhaseGerm

/-! Smoothness of the same, fixed section's actual inverse phase
on its entire saturated domain. Translate the section itself at
each point, then undo that translation by actual right multiplication. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1450000
set_option maxRecDepth 2048
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false

noncomputable section
namespace Cannas.ActualBookNearbyFree.BookActualCenteredOrbitSection
open Set Function Filter Topology TopologicalSpace
open scoped ContDiff Manifold

variable {G E H X V : Type*} [Group G]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup H] [NormedSpace ℝ H]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  [TopologicalSpace X] [ChartedSpace E X] [MulAction G X]
  [TopologicalSpace G] [ChartedSpace V G] [T2Space X] [CompactSpace G] [ContinuousSMul G X]
  [ChartedSpace H (BookBandOrbitQuotient G X)]
local notation "Q" => (BookBandOrbitQuotient G X)
local notation "p" => (bookBandOrbitClass G : X → Q)
local notation "IX" => 𝓘(ℝ,E)
local notation "IQ" => 𝓘(ℝ,H)
local notation "IV" => 𝓘(ℝ,V)
variable {x : X} (S : BookActualCenteredOrbitSection (E:=E) (H:=H) G x)
variable (hFree : ∀ (g : G) (z : X), g • z = z → g = 1)
variable (hA : ContMDiff ((𝓘(ℝ,V)).prod (𝓘(ℝ,E))) 𝓘(ℝ,E) ∞ (fun z : G×X => z.1 • z.2))

/-- Recenter using the actual phase at z, translating the same
section on its whole unchanged base, not choosing another section. -/
def recenterAtSameBase (z : S.saturation) :
    BookActualCenteredOrbitSection (E:=E) (H:=H) G z.val where
  base := S.base
  memCenter := z.property
  lift q := S.phase hFree z • S.lift q
  smooth := (hA.comp (contMDiff_const.prodMk contMDiff_id)).comp S.smooth
  projection q := (book_actual_fixed_orbit_class_smul G (S.phase hFree z) (S.lift q)).trans
    (S.projection q)
  center := S.phase_spec hFree z

omit [T2Space X] [CompactSpace G] [ContinuousSMul G X] in
/-- The recentered section has literally the same base and
saturated domain. By actual free-phase uniqueness, the phase
readout of the old section is recovered by right multiplication. -/
theorem phase_eq_recentered_mul (z w : S.saturation) :
    S.phase hFree w = (S.recenterAtSameBase hFree hA z).phase hFree w * S.phase hFree z := by
  let R := S.recenterAtSameBase hFree hA z
  apply (S.phase_unique hFree w (R.phase hFree w * S.phase hFree z) ?_).symm
  rw [mul_smul]
  exact R.phase_spec hFree w

variable [FiniteDimensional ℝ E] [CompleteSpace V] [CompleteSpace H]

include hA in
/-- The actual phase belonging to the single fixed original
section is native smooth at every point of the entire original
open saturation. It is not merely smooth at the section center. -/
theorem whole_phase_smooth
    (hp : ContMDiff IX IQ ∞ p)
    (hMul : ContMDiff ((IV).prod IV) IV ∞ (fun a : G×G => a.1*a.2))
    (hO : ∀ z : S.saturation,
      Injective (mfderiv IV IX (fun g : G => g • z.val) (1:G) : V →L[ℝ] E)) :
    ContMDiff IX IV ∞ (S.phase hFree) := by
  intro z
  let R := S.recenterAtSameBase hFree hA z
  let h : S.saturation → G := fun w => R.phaseGerm hFree w.val
  have hInv : ContMDiffAt IX ((IV).prod IQ) ∞
      (fun w : X => (R.phaseGerm hFree w,p w)) z.val :=
    R.phase_product_germ_smooth_at hFree hp hA (hO z)
  have hC : ContMDiffAt IX IV ∞ (R.phaseGerm hFree) z.val :=
    contMDiffAt_fst.comp z.val hInv
  have hH : ContMDiffAt IX IV ∞ h z :=
    hC.comp z contMDiff_subtype_val.contMDiffAt
  have hRight : ContMDiff IV IV ∞ (fun a : G => a*S.phase hFree z) :=
    hMul.comp (contMDiff_id.prodMk contMDiff_const)
  have hEq : S.phase hFree = fun w : S.saturation => h w * S.phase hFree z := by
    funext w
    change S.phase hFree w = R.phaseGerm hFree w.val * S.phase hFree z
    rw [R.phase_germ_on_open hFree (w : R.saturation)]
    exact S.phase_eq_recentered_mul hFree hA z w
  rw [hEq]
  exact hRight.contMDiffAt.comp z hH

end Cannas.ActualBookNearbyFree.BookActualCenteredOrbitSection
