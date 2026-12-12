import CannasHarness.Chapter29ActualBoundaryPivotData
import CannasHarness.Chapter29ActiveRealNormalKernel
import CannasHarness.Chapter29ActualZeroFixedKernelDiffeomorph
set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 11000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Module
open scoped Topology ContDiff
namespace CannasHarness.Chapter29ActualBoundaryPivotOpenSlice
open CannasHarness.Chapter28MinimalHalfspaceSelection
open CannasHarness.Chapter28SelectedIntegralSurjectivity
open CannasHarness.Chapter29AffineKernelMomentZero
open CannasHarness.Chapter29OriginalKernelZeroManifold
open CannasHarness.Chapter29ActualZeroFixedKernelDiffeomorph
open CannasHarness.Chapter29OriginalKernelPivotData
open CannasHarness.Chapter29ActiveRealNormalKernel
open CannasHarness.Chapter29ActualBoundaryPivotData
variable {D I : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
  (Gamma : AddSubgroup D) (normal : I→Gamma) (bounds : I→ℝ) {m n : ℕ}
  (Z0 : Basis (Fin m) ℤ Gamma) (R0 : Basis (Fin m) ℝ D) (h0 : ∀i,(Z0 i).val=R0 i)
  (P : Set (D→L[ℝ]ℝ))
  (S : ActualIrredundantHalfspaceSelection (actualOriginalNormalEvaluation Gamma normal) bounds P)
  {xi : D→L[ℝ]ℝ} (B : ActualBoundaryPivotData (n:=n) Gamma normal bounds P S xi)
local notation "NN" => ActualBoundaryNonpivot Gamma normal bounds P S B
local notation "E" => actualPivotIndexEquiv B.pivot.index
local notation "R" => actualPeriodBasisRealExtension Gamma Z0 R0 h0 B.pivot.basis
local notation "Z" => ActualOriginalKernelZeroLevel Gamma normal bounds S.indices

/-- Moment readout from precisely the ACTUAL k=1..n pivot complex
coordinates. The real frame extends the same constructed pivot basis. -/
def actualBoundaryPivotMoment (w : Fin n→ℂ) : D→L[ℝ]ℝ :=
  ∑k : Fin n,(bounds (B.pivot.index k).val-Complex.normSq (w k)/2)•
    ((R).coord k).toContinuousLinearMap
local notation "M" => actualBoundaryPivotMoment Gamma normal bounds Z0 R0 h0 P S B

theorem actualBoundaryPivotMoment_normal (w : Fin n→ℂ) (k : Fin n) :
    M w (normal (B.pivot.index k).val).val=bounds (B.pivot.index k).val-Complex.normSq (w k)/2 := by
  rw [B.pivot.normal_value,←actualPeriodBasisRealExtension_value Gamma Z0 R0 h0 B.pivot.basis]
  simp [actualBoundaryPivotMoment,Basis.coord_apply,Basis.repr_self,Finsupp.single_apply]

/-- The readout is the unique covector with the actual pivot affine
equations;proof via the real basis of the SAME original lattice. -/
theorem actualBoundaryPivotMoment_eq_of_pivot_norms (w : Fin n→ℂ) (v : D→L[ℝ]ℝ)
    (h : ∀k : Fin n,Complex.normSq (w k)=2*(bounds (B.pivot.index k).val-v (normal (B.pivot.index k).val).val)) :
    M w=v := by
  have he : (M w).toLinearMap=v.toLinearMap := (R).ext (by
    intro k
    change M w ((R) k)=v ((R) k)
    have hv := h k
    have hf := actualBoundaryPivotMoment_normal Gamma normal bounds Z0 R0 h0 P S B w k
    have hh : (normal (B.pivot.index k).val).val=(R) k :=
      (congrArg Subtype.val (B.pivot.normal_value k)).trans
        (actualPeriodBasisRealExtension_value Gamma Z0 R0 h0 B.pivot.basis k).symm
    rw [hh] at hv hf
    linarith)
  ext x
  exact congrArg (fun T : D→ₗ[ℝ]ℝ↦T x) he

theorem actualBoundaryPivotMoment_contDiff : ContDiff ℝ ∞ M := by
  have hW (k : Fin n) : ContDiff ℝ ∞
      (fun w : Fin n→ℂ↦bounds (B.pivot.index k).val-Complex.normSq (w k)/2) := by
    have hr : ContDiff ℝ ∞ (fun w : Fin n→ℂ↦(w k).re) :=
      Complex.reCLM.contDiff.comp (contDiff_apply ℝ ℂ k)
    have hi : ContDiff ℝ ∞ (fun w : Fin n→ℂ↦(w k).im) :=
      Complex.imCLM.contDiff.comp (contDiff_apply ℝ ℂ k)
    have h := (contDiff_const (c:=bounds (B.pivot.index k).val)).sub
      (((hr.mul hr).add (hi.mul hi)).mul (contDiff_const (c:=(1/2 : ℝ))))
    convert! h using 1
    funext w
    rw [Complex.normSq_apply]
    ring
  exact ContDiff.sum (fun k (_ : k∈Finset.univ)↦
    (hW k).smul (contDiff_const (c:=((R).coord k).toContinuousLinearMap)))

/-- Literal open pivot domain: all actual NONPIVOT inequalities are
strict. Arbitrarily many pivot complex coordinates may vanish. -/
def actualBoundaryPivotWindow : Set (Fin n→ℂ) :=
  {w | ∀i : NN,M w (normal i.val.val).val<bounds i.val.val}
local notation "W" => actualBoundaryPivotWindow Gamma normal bounds Z0 R0 h0 P S B

theorem actualBoundaryPivotWindow_open : IsOpen W := by
  have hEq : W=⋂i : NN,{w : Fin n→ℂ | M w (normal i.val.val).val<bounds i.val.val} := by
    ext w
    simp [actualBoundaryPivotWindow]
  rw [hEq]
  exact isOpen_iInter_of_finite (fun i↦isOpen_lt
    ((ContinuousLinearMap.apply ℝ ℝ (normal i.val.val).val).continuous.comp
      (actualBoundaryPivotMoment_contDiff Gamma normal bounds Z0 R0 h0 P S B).continuous) continuous_const)

theorem actualBoundaryPivotWindow_feasible (w : Fin n→ℂ) (hw : w∈W) : M w∈P := by
  apply (congrArg (fun T : Set (D→L[ℝ]ℝ)↦M w∈T) S.carrier).mpr
  intro i hi
  let j : S.indices := ⟨i,hi⟩
  obtain ⟨k|c,hEq⟩ := (E).surjective j
  · have hk : B.pivot.index k=j := (actualPivotIndexEquiv_pivot B.pivot.index k).symm.trans hEq
    change M w (normal j.val).val≤bounds j.val
    rw [←hk,actualBoundaryPivotMoment_normal]
    linarith [Complex.normSq_nonneg (w k)]
  · have hc : c.val=j := (actualPivotIndexEquiv_free B.pivot.index c).symm.trans hEq
    change M w (normal j.val).val≤bounds j.val
    exact hc ▸ (hw c).le

/-- Correct root window around a lift of EVERY feasible original
value,including boundary:the complete active coverage forces every
nonpivot square-root radicand genuinely positive. -/
theorem actualBoundaryPivotWindow_has_original_value (hxi : xi∈P) :
    ∃w : Fin n→ℂ,w∈W∧M w=xi := by
  have hh := (congrArg (fun T : Set (D→L[ℝ]ℝ)↦xi∈T) S.carrier).mp hxi
  let w : Fin n→ℂ := fun k↦actualMomentLevelPoint Gamma normal bounds S.indices xi (B.pivot.index k)
  have hm : M w=xi := actualBoundaryPivotMoment_eq_of_pivot_norms Gamma normal bounds Z0 R0 h0 P S B
    w xi (fun k↦actualMomentLevelPoint_squared_norm Gamma normal bounds S.indices xi hh (B.pivot.index k))
  exact ⟨w,fun i↦by rw [hm];exact actualBoundaryNonpivot_strict Gamma normal bounds P S B hxi i,hm⟩

/-- Actual original ambient reconstruction:keep all pivot complex
coordinates,and choose POSITIVE REAL square roots at every nonpivot. -/
def actualBoundaryPivotFill (w : Fin n→ℂ) : S.indices→ℂ :=
  fun i↦Sum.elim w (fun c : NN↦actualMomentLevelPoint Gamma normal bounds S.indices (M w) c.val)
    ((E).symm i)
local notation "fill" => actualBoundaryPivotFill Gamma normal bounds Z0 R0 h0 P S B

theorem actualBoundaryPivotFill_pivot (w : Fin n→ℂ) (k : Fin n) :
    fill w (B.pivot.index k)=w k := by
  conv_lhs => rw [←actualPivotIndexEquiv_pivot B.pivot.index k]
  simp [actualBoundaryPivotFill]

theorem actualBoundaryPivotFill_nonpivot (w : Fin n→ℂ) (i : NN) :
    fill w i.val=(Real.sqrt (2*(bounds i.val.val-M w (normal i.val.val).val)) : ℂ) := by
  conv_lhs => rw [←actualPivotIndexEquiv_free B.pivot.index i]
  simp [actualBoundaryPivotFill,actualMomentLevelPoint]

theorem actualBoundaryPivotFill_nonpivot_positive (w : Fin n→ℂ) (hw : w∈W) (i : NN) :
    0<(fill w i.val).re∧(fill w i.val).im=0 := by
  rw [actualBoundaryPivotFill_nonpivot,Complex.ofReal_re,Complex.ofReal_im]
  exact ⟨Real.sqrt_pos.2 (by linarith [hw i]),rfl⟩

theorem actualBoundaryPivotFill_norms (w : Fin n→ℂ) (hw : w∈W) (i : S.indices) :
    Complex.normSq (fill w i)=2*(bounds i.val-M w (normal i.val).val) := by
  obtain ⟨k|c,rfl⟩ := (E).surjective i
  · rw [actualPivotIndexEquiv_pivot,actualBoundaryPivotFill_pivot,actualBoundaryPivotMoment_normal]
    ring
  · rw [actualPivotIndexEquiv_free,actualBoundaryPivotFill_nonpivot,Complex.normSq_ofReal]
    exact Real.mul_self_sqrt (by linarith [hw c])

/-- This is an actual point of the literal original moment-zero level,
not a level-valued/slice witness assumed independently of the formulas. -/
def actualBoundaryPivotZeroSection (w : W) : Z :=
  ⟨fill w.val,(actual_restricted_zero_iff_original_covector Gamma normal bounds S.indices (fill w.val)).mpr
    ⟨M w.val,actualBoundaryPivotFill_norms Gamma normal bounds Z0 R0 h0 P S B w.val w.property⟩⟩
local notation "secZ" => actualBoundaryPivotZeroSection Gamma normal bounds Z0 R0 h0 P S B

theorem actualBoundaryPivotZeroSection_injective : Function.Injective secZ := by
  intro w z h
  apply Subtype.ext
  funext k
  have he := congrArg (fun a : Z↦a.val (B.pivot.index k)) h
  exact (actualBoundaryPivotFill_pivot Gamma normal bounds Z0 R0 h0 P S B w.val k).symm.trans
    (he.trans (actualBoundaryPivotFill_pivot Gamma normal bounds Z0 R0 h0 P S B z.val k))
end CannasHarness.Chapter29ActualBoundaryPivotOpenSlice
