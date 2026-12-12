import CannasHarness.Chapter29BoundaryPivotActiveNormalSpan
import CannasHarness.Chapter29OriginalResidualActiveStabilizer
set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 17000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Module Topology
open scoped Manifold ContDiff
namespace CannasHarness.Chapter29ActualResidualIntrinsicStabilizer
open CannasHarness.Chapter28IntegerTorusKernel
open CannasHarness.Chapter28MinimalHalfspaceSelection
open CannasHarness.Chapter28SelectedIntegralSurjectivity
open CannasHarness.Chapter28AnyActiveBasisExtension
open CannasHarness.Chapter29OriginalKernelPivotData
open CannasHarness.Chapter29ActiveRealNormalKernel
open CannasHarness.Chapter29OriginalZeroOrbitQuotient
open CannasHarness.Chapter29OriginalResidualMoment
open CannasHarness.Chapter29OriginalResidualTorusAction
open CannasHarness.Chapter29BookUnitPeriod
open CannasHarness.Chapter29ActualBoundaryPivotData
open CannasHarness.Chapter29ActualBoundaryPivotOpenSlice
open CannasHarness.Chapter29ActualBoundaryPivotQuotientChart
open CannasHarness.Chapter29ActualBoundaryPivotMarking
open CannasHarness.Chapter29ActualBoundaryPivotEquivariant
open CannasHarness.Chapter29BoundaryPivotActiveNormalSpan
open CannasHarness.Chapter29OriginalResidualActiveStabilizer
variable {D I : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
  (Gamma : AddSubgroup D) (normal : I→Gamma) (bounds : I→ℝ) {m n : ℕ}
  (Z0 : Basis (Fin m) ℤ Gamma) (R0 : Basis (Fin m) ℝ D) (h0 : ∀i,(Z0 i).val=R0 i)
  (P : Set (D→L[ℝ]ℝ))
  (S : ActualIrredundantHalfspaceSelection (actualOriginalNormalEvaluation Gamma normal) bounds P)
  (hCompact : IsCompact P) (q : D→L[ℝ]ℝ) (hq : q∈P)
  (hPrim : ∀i∈S.indices,∀k : ℤ,∀v : Gamma,normal i=k•v→IsUnit k)
  (hCharts : ∀p∈P.extremePoints ℝ,Nonempty (ActualOriginalIntegralOrthantGerm (J:=Fin n) Gamma P p))
local notation "TR" => Fin n→Circle
local notation "Q0" => ActualOriginalZeroOrbitQuotient Gamma normal bounds Z0 P S
local notation "muQ" => actualOriginalResidualMoment Gamma normal bounds Z0 R0 h0 P S hCompact q hq hPrim hCharts
local notation "resAct" => actualResidualTorusAction Gamma normal bounds Z0 P S hCompact q hq hPrim hCharts
local notation "HH" => actualOriginalResidualStabilizer Gamma normal bounds Z0 P S hCompact q hq hPrim hCharts
local notation "expB" => actualBookResidualParameterExp Gamma normal bounds Z0 R0 h0 P S hCompact q hq hPrim hCharts
local notation "spanA" => actualActiveOriginalNormalSpan Gamma normal bounds P S

/-- Intrinsic EXPONENTIAL realization of the FULL actual canonical
stabilizer: precisely the original period-one exponential of the
real span of all active original normal directions. Neither a
connected-component replacement nor an abstract dimension match. -/
theorem actualOriginalResidualStabilizer_mem_iff_active_normal_exp (b : Q0) (g : TR) :
    g∈HH b↔∃v∈spanA (muQ b),expB v 1=g := by
  classical
  have hb : muQ b∈P :=
    (congrArg (fun U : Set (D→L[ℝ]ℝ)↦muQ b∈U)
      (actualOriginalResidualMoment_image Gamma normal bounds Z0 R0 h0 P S hCompact q hq hPrim hCharts)).mp ⟨b,rfl⟩
  let C := actualBoundaryPivots Gamma normal bounds P S hCompact hPrim hCharts (muQ b) hb
  let V0 := actualBoundaryQuotientWindow Gamma normal bounds Z0 R0 h0 P S hCompact q hq hPrim hCharts C
  let beta : V0 := ⟨b,actualBoundaryQuotientWindow_contains_fiber Gamma normal bounds Z0 R0 h0 P S
    hCompact q hq hPrim hCharts C hb b rfl⟩
  let w := actualBoundaryQuotientRead Gamma normal bounds Z0 R0 h0 P S hCompact q hq hPrim hCharts C beta
  let R := actualPeriodBasisRealExtension Gamma Z0 R0 h0 C.pivot.basis
  let mark := actualBoundaryPivotResidualMarking Gamma normal bounds P S hCompact q hq hPrim hCharts C
  let theta : D→TR := fun v↦nativeProductExp (fun k : Fin n↦2*Real.pi*1*R.coord k v)
  have hmark (v : D) : mark (theta v)=expB v 1 :=
    actualBoundaryPivotMarking_book_exp Gamma normal bounds Z0 R0 h0 P S hCompact q hq hPrim hCharts C v 1
  have hw : (actualBoundaryQuotientSection Gamma normal bounds Z0 R0 h0 P S hCompact q hq hPrim hCharts C w).val=b :=
    congrArg Subtype.val (actualBoundaryQuotientSection_read Gamma normal bounds Z0 R0 h0 P S hCompact q hq hPrim hCharts C beta)
  have hzero (k : Fin n) : w.val k=0↔muQ b (normal (C.pivot.index k).val).val=bounds (C.pivot.index k).val := by
    have hh : muQ b (normal (C.pivot.index k).val).val=bounds (C.pivot.index k).val-Complex.normSq (w.val k)/2 :=
      actualBoundaryPivotQuotientHomeomorph_moment Gamma normal bounds Z0 R0 h0 P S hCompact q hq hPrim hCharts C beta k
    constructor
    · intro hz;rw [hz,Complex.normSq_zero] at hh;linarith
    · intro h;apply Complex.normSq_eq_zero.mp;linarith
  have hFix (t : TR) : resAct (mark t) b=b↔∀k : Fin n,w.val k≠0→t k=1 := by
    have hh := actualBoundaryPivotSection_stabilizer_iff Gamma normal bounds Z0 R0 h0 P S hCompact q hq hPrim hCharts C t w
    rw [hw] at hh
    exact hh
  have hS (v : D) : v∈spanA (muQ b)↔∀k : Fin n,w.val k≠0→R.coord k v=0 := by
    have hh := actualActiveOriginalNormalSpan_iff_pivot_coords Gamma normal bounds Z0 R0 h0 P S C v
    constructor
    · intro hv k hk
      exact hh.mp hv k (fun ha↦hk ((hzero k).mpr ha))
    · intro hv
      exact hh.mpr (fun k hk↦hv k (fun hz↦hk ((hzero k).mp hz)))
  rw [actualOriginalResidualStabilizer_mem]
  constructor
  · intro hg
    let t : TR := mark.symm g
    have ht : mark t=g := mark.apply_symm_apply g
    have htFix : ∀k : Fin n,w.val k≠0→t k=1 := (hFix t).mp (ht.symm ▸ hg)
    choose a ha using fun k : Fin n↦Circle.exp_surjective (t k)
    let coeff : Fin n→ℝ := fun k↦if w.val k=0 then a k/(2*Real.pi) else 0
    let v : D := ∑k : Fin n,coeff k•R k
    have hC (k : Fin n) : R.coord k v=coeff k := by
      change R.coord k (∑j : Fin n,coeff j•R j)=coeff k
      rw [map_sum]
      simp [map_smul,smul_eq_mul,Basis.coord_apply,Basis.repr_self,Finsupp.single_apply]
    have hv : v∈spanA (muQ b) := (hS v).mpr (fun k hk↦(hC k).trans (if_neg hk))
    have he : theta v=t := by
      funext k
      change Circle.exp (2*Real.pi*1*R.coord k v)=t k
      rw [mul_one,hC]
      by_cases hk : w.val k=0
      · have hn : 2*Real.pi≠0 := by positivity
        rw [show coeff k=a k/(2*Real.pi) from if_pos hk,
          mul_comm (2*Real.pi) (a k/(2*Real.pi)),div_mul_cancel₀ _ hn,ha]
      · rw [show coeff k=0 from if_neg hk,mul_zero,Circle.exp_zero,htFix k hk]
    exact ⟨v,hv,(hmark v).symm.trans ((congrArg mark he).trans ht)⟩
  · rintro ⟨v,hv,rfl⟩
    rw [←hmark]
    apply (hFix (theta v)).mpr
    intro k hk
    change Circle.exp (2*Real.pi*1*R.coord k v)=1
    rw [(hS v).mp hv k hk,mul_zero,Circle.exp_zero]

theorem actualOriginalResidualStabilizer_eq_active_normal_exp (b : Q0) :
    (HH b : Set TR)=(fun v : D↦expB v 1) '' (spanA (muQ b) : Set D) := by
  ext g
  exact actualOriginalResidualStabilizer_mem_iff_active_normal_exp Gamma normal bounds Z0 R0 h0 P S
    hCompact q hq hPrim hCharts b g
end CannasHarness.Chapter29ActualResidualIntrinsicStabilizer
