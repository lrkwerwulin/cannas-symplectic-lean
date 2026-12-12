import CannasHarness.Chapter30ActualGlobalActionKernel
import CannasHarness.Chapter30ActualCommonInfinitesimalStabilizer
import CannasHarness.Chapter27NativeCriticalFixedCircle
import CannasHarness.Chapter28ActualStockPeriodOneCircleRestriction

/-! Finite ineffective kernels are detected by the actual native
period-one differential, and exactly by the no-global-lattice-circle
hypothesis in the earlier original torus critical-null result. -/
set_option autoImplicit false
set_option warningAsError true
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
noncomputable section
open Set Function Topology Manifold
open scoped ContDiff Manifold
namespace CannasHarness.Smooth.Ch30ActualAffineSupport

open Ch27ClosedLiftLattice Ch27GeneralConvexity
open CannasHarness.Chapter28ActualStockPeriodActionJet
open CannasHarness.Chapter28ActualStockPeriodExponentialJet
open CannasHarness.Chapter28ActualStockPeriodOneCircleRestriction
open CannasHarness.Chapter29StandardCircleProductManifold

variable {I : Type} {E M : Type*} [Fintype I]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
local notation "D" => CircleProductModel I
local notation "T" => (I → Circle)
local notation "IT" => 𝓘(ℝ,D)
local notation "IR" => 𝓘(ℝ,ℝ)
local notation "IE" => 𝓘(ℝ,E)
local instance stockAtlas : ChartedSpace (CircleProductModel I) (I → Circle) :=
  standardCircleProductChartedSpace I

omit [IsManifold 𝓘(ℝ,E) ∞ M] in
/-- The actual orbit along the period-one line has the original
fundamental field as its velocity at the original point. -/
theorem actual_stock_orbit_period_line_initial_jet
    (ψ : SmoothAction D T E M) (v : I → ℝ) (p : M) :
    HasMFDerivAt IR IE (fun t : ℝ => ψ.action (actualTorusPeriodization (t • v)) p) 0
      (ContinuousLinearMap.toSpanSingleton ℝ (ψ.fundamental (actualStockPeriodExponentialJet v) p)) := by
  let O : T → M := fun g => ψ.action g p
  let γ : ℝ → T := fun s => actualTorusPeriodization (s • v)
  have hO : ContMDiff IT IE ∞ O := ψ.smooth.comp (contMDiff_id.prodMk contMDiff_const)
  have h0 : γ 0 = 1 := by change actualTorusPeriodization ((0 : ℝ) • v) = 1; rw [zero_smul, actualTorusPeriodization_zero]
  have hChain := (hO.mdifferentiableAt (x := γ 0) (by simp)).hasMFDerivAt.comp
    (0 : ℝ) (actualStockPeriodLine_hasMFDerivAt v)
  change HasMFDerivAt IR IE (O ∘ γ) 0
    ((mfderiv IT IE O (γ 0)).comp
      (ContinuousLinearMap.toSpanSingleton ℝ (actualStockPeriodExponentialJet v))) at hChain
  rw [h0, ContinuousLinearMap.comp_toSpanSingleton] at hChain
  exact hChain

/-- An actual common infinitesimal stabilizer direction lies in the
closed lift for its *whole* actual one-parameter subgroup, and
conversely. The translation step uses the ORIGINAL action law. -/
theorem actual_stock_common_jet_iff_period_line_in_kernel
    (ψ : SmoothAction D T E M) (v : I → ℝ) :
    actualStockPeriodExponentialJet v ∈ actualCommonInfinitesimalStabilizer ψ ↔
      ∀ t : ℝ, actualTorusPeriodization (t • v) ∈ actualGlobalSmoothActionKernel ψ := by
  let γ : ℝ → T := fun t => actualTorusPeriodization (t • v)
  have hγ : ContMDiff IR IT ∞ γ :=
    (actualStockPeriodExp_native_smooth (K := I)).comp (contDiff_id.smul contDiff_const).contMDiff
  have h0 : γ 0 = 1 := by change actualTorusPeriodization ((0 : ℝ) • v) = 1; rw [zero_smul, actualTorusPeriodization_zero]
  have hAdd (x y : ℝ) : γ (x+y) = γ x * γ y := by
    change actualTorusPeriodization ((x+y) • v) =
      actualTorusPeriodization (x • v) * actualTorusPeriodization (y • v)
    rw [add_smul, actualTorusPeriodization_add]
  rw [actual_mem_common_infinitesimal_stabilizer]
  constructor
  · intro h t
    apply (actual_mem_global_smooth_action_kernel ψ _).mpr
    intro p
    let c : ℝ → M := fun s => ψ.action (γ s) p
    have hc : ContMDiff IR IE ∞ c := ψ.smooth.comp (hγ.prodMk contMDiff_const)
    have hz (s : ℝ) : mfderiv IR IE c s = 0 := by
      let B : ℝ → M := fun u => ψ.action (γ u) (c s)
      let a : ℝ → ℝ := fun u => u - s
      have ha : HasMFDerivAt IR IR a s (ContinuousLinearMap.id ℝ ℝ) :=
        ((hasFDerivAt_id s).sub_const s).hasMFDerivAt
      have hb : HasMFDerivAt IR IE B 0 0 := by
        have he := actual_stock_orbit_period_line_initial_jet ψ v (c s)
        rw [h (c s), ContinuousLinearMap.toSpanSingleton_zero] at he
        exact he
      have hBS : HasMFDerivAt IR IE B (a s) 0 := by
        change HasMFDerivAt IR IE B (s-s) 0
        rwa [sub_self]
      have heq : B ∘ a = c := by
        funext u
        change ψ.action (γ (u-s)) (ψ.action (γ s) p) = ψ.action (γ u) p
        rw [←ψ.mul, ←hAdd, sub_add_cancel]
      have hk := hBS.comp s ha
      rw [heq, ContinuousLinearMap.zero_comp] at hk
      exact hk.mfderiv
    have hc0 : c 0=p := by change ψ.action (γ 0) p = p; rw [h0,ψ.one]
    exact ((native_zero_derivative_locallyConstant c hc hz).apply_eq_of_preconnectedSpace t 0).trans hc0
  · intro h p
    have he : (fun t : ℝ => ψ.action (actualTorusPeriodization (t • v)) p) = fun _ : ℝ => p :=
      funext (fun t => (actual_mem_global_smooth_action_kernel ψ _).mp (h t) p)
    have hD := (actual_stock_orbit_period_line_initial_jet ψ v p).mfderiv
    rw [he, mfderiv_const] at hD
    have hv := DFunLike.congr_fun hD (1 : ℝ)
    change (0:E) = (1:ℝ) • ψ.fundamental (actualStockPeriodExponentialJet v) p at hv
    rw [one_smul] at hv
    exact hv.symm

/-- The real full-line space of the actual closed lift corresponds
as a submodule, not only at its zero/nonzero test. -/
theorem actual_stock_common_jet_comap_eq_full_line_space
    (ψ : SmoothAction D T E M) :
    (actualCommonInfinitesimalStabilizer ψ).comap
      (actualStockPeriodExponentialJet (K := I)).toLinearMap =
      fullRealLineSpace (actualTorusClosedLift (actualGlobalSmoothActionKernel ψ)) := by
  ext v
  exact actual_stock_common_jet_iff_period_line_in_kernel ψ v

theorem actual_stock_finite_kernel_has_zero_common_jet
    (ψ : SmoothAction D T E M) (hF : Finite (actualGlobalSmoothActionKernel ψ)) :
    actualCommonInfinitesimalStabilizer ψ = ⊥ := by
  letI : Finite (actualGlobalSmoothActionKernel ψ) := hF
  refine le_antisymm (fun X hX => ?_) bot_le
  rw [Submodule.mem_bot]
  obtain ⟨v,rfl⟩ := (actualStockPeriodExponentialJet_bijective (K := I)).2 X
  have hLine := (actual_stock_common_jet_iff_period_line_in_kernel ψ v).mp hX
  let γ : ℝ → actualGlobalSmoothActionKernel ψ := fun t => ⟨actualTorusPeriodization (t • v), hLine t⟩
  have hγ : Continuous γ :=
    (actualTorusPeriodization_continuous.comp (continuous_id.smul continuous_const)).subtype_mk _
  have hC := (isPreconnected_range hγ).subsingleton
  have he : (fun t : ℝ => actualTorusPeriodization (t • v)) = fun _ : ℝ => (1 : T) := by
    funext t
    have ht : γ t = γ 0 := hC (mem_range_self t) (mem_range_self 0)
    simpa only [γ, zero_smul, actualTorusPeriodization_zero] using congrArg Subtype.val ht
  have hJ := (actualStockPeriodLine_hasMFDerivAt v).mfderiv
  rw [he, mfderiv_const] at hJ
  have hv := DFunLike.congr_fun hJ (1 : ℝ)
  change (0:D) = (1:ℝ) • actualStockPeriodExponentialJet v at hv
  rw [one_smul] at hv
  exact hv.symm

/-- This is the normalized monomial condition used by the exact
historical critical-source Liouville-null theorem. -/
theorem actual_stock_zero_common_jet_imp_integer_circle_moves
    (ψ : SmoothAction D T E M) (hK : actualCommonInfinitesimalStabilizer ψ = ⊥) :
    ∀ k : I → ℤ, k ≠ 0 → ∃ (p : M) (z : Fin 1 → Circle),
      ψ.action (actualStockIntegerCircle k z) p ≠ p := by
  intro k hk
  by_contra! hAll
  let v := realIntegerLatticePoint k
  have hFix (t : ℝ) : actualTorusPeriodization (t • v) ∈ actualGlobalSmoothActionKernel ψ := by
    have he : actualStockIntegerCircle k (actualTorusPeriodization (t • (1 : Fin 1 → ℝ))) =
        actualTorusPeriodization (t • v) := funext (fun i => actualStockIntegerCircle_period k t i)
    rw [←he]
    exact (actual_mem_global_smooth_action_kernel ψ _).mpr
      (fun p => hAll p (actualTorusPeriodization (t • (1 : Fin 1 → ℝ))))
  have hV := (actual_stock_common_jet_iff_period_line_in_kernel ψ v).mpr hFix
  rw [hK, Submodule.mem_bot, ←map_zero (actualStockPeriodExponentialJet (K := I))] at hV
  have hv : v = 0 := (actualStockPeriodExponentialJet_bijective (K := I)).1 hV
  apply hk
  funext i
  have hi : (k i : ℝ) = 0 := congrFun hv i
  exact_mod_cast hi

variable [T2Space M]

omit [IsManifold 𝓘(ℝ,E) ∞ M] in
theorem actual_stock_integer_circle_moves_imp_finite_kernel
    (ψ : SmoothAction D T E M)
    (hMove : ∀ k : I → ℤ, k ≠ 0 → ∃ (p : M) (z : Fin 1 → Circle),
      ψ.action (actualStockIntegerCircle k z) p ≠ p) :
    Finite (actualGlobalSmoothActionKernel ψ) := by
  apply (actual_global_smooth_action_kernel_finite_iff_discrete ψ).2
  by_contra hND
  obtain ⟨k,hk,hAll⟩ := actual_closed_nondiscrete_torus_subgroup_contains_integer_circle
    (actualGlobalSmoothActionKernel ψ) (actual_global_smooth_action_kernel_closed ψ) hND
  obtain ⟨p,z,hp⟩ := hMove k hk
  have he : actualStockIntegerCircle k z = fun i => (z 0)^(k i) := by
    funext i
    change (∏ j : Fin 1, (z j)^(k i))=(z 0)^(k i)
    exact Fin.prod_univ_one _
  apply hp
  rw [he]
  exact (actual_mem_global_smooth_action_kernel ψ _).mp (hAll (z 0)) p

/-- No assertion that a finite kernel is trivial, that a point
stabilizer is finite, or that the action is free. -/
theorem actual_stock_finite_global_kernel_iff_zero_common_jet
    (ψ : SmoothAction D T E M) :
    Finite (actualGlobalSmoothActionKernel ψ) ↔ actualCommonInfinitesimalStabilizer ψ = ⊥ :=
  ⟨actual_stock_finite_kernel_has_zero_common_jet ψ,
    fun h => actual_stock_integer_circle_moves_imp_finite_kernel ψ
      (actual_stock_zero_common_jet_imp_integer_circle_moves ψ h)⟩

theorem actual_stock_finite_global_kernel_iff_integer_circle_moves
    (ψ : SmoothAction D T E M) :
    Finite (actualGlobalSmoothActionKernel ψ) ↔
      ∀ k : I → ℤ, k ≠ 0 → ∃ (p : M) (z : Fin 1 → Circle),
        ψ.action (actualStockIntegerCircle k z) p ≠ p :=
  ⟨fun h => actual_stock_zero_common_jet_imp_integer_circle_moves ψ
      (actual_stock_finite_kernel_has_zero_common_jet ψ h),
    actual_stock_integer_circle_moves_imp_finite_kernel ψ⟩

#print axioms actual_stock_orbit_period_line_initial_jet
#print axioms actual_stock_common_jet_iff_period_line_in_kernel
#print axioms actual_stock_common_jet_comap_eq_full_line_space
#print axioms actual_stock_finite_kernel_has_zero_common_jet
#print axioms actual_stock_zero_common_jet_imp_integer_circle_moves
#print axioms actual_stock_integer_circle_moves_imp_finite_kernel
#print axioms actual_stock_finite_global_kernel_iff_zero_common_jet
#print axioms actual_stock_finite_global_kernel_iff_integer_circle_moves

end CannasHarness.Smooth.Ch30ActualAffineSupport
