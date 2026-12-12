import CannasHarness.Chapter30ActualRationalTorusPeriod
import CannasHarness.Chapter30ActualFiniteStockTorusKernel
import CannasHarness.Chapter30ActualMomentAffineAnnihilator

/-! Original critical-source census from the literal moment equation,
actual one-parameter orbit jets, and the real period subgroup.
The exact integer-circle criterion is an equivalence. The finite
rational fixed-point census is only a cover, not an equivalence. -/
set_option autoImplicit false
set_option warningAsError true
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
noncomputable section
open Set Function Filter Topology Manifold Module
open scoped ContDiff Manifold
namespace CannasHarness.Smooth.Ch30FiniteCyclicNull
open Ch30ActualAffineSupport Ch27ClosedLiftLattice Ch27GeneralConvexity
open CannasHarness.Chapter28ActualStockPeriodActionJet
open CannasHarness.Chapter28ActualStockPeriodExponentialJet
open CannasHarness.Chapter28ActualStockPeriodOneCircleRestriction
open CannasHarness.Chapter29StandardCircleProductManifold

section Arbitrary
variable {D G E M : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
  [FiniteDimensional ℝ D] [Group G] [TopologicalSpace G] [ChartedSpace D G]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
local notation "IE" => 𝓘(ℝ,E)
local notation "TD" => (D →L[ℝ] ℝ)

/-- Native rank loss is exactly a nonzero fundamental vector which
vanishes at that actual point. This uses nondegeneracy and the
literal signed original moment equation. -/
theorem actual_pointwise_moment_rankloss_iff_nonzero_fundamental_zero
    (ψ : SmoothAction D G E M) (w : SymplecticForm E M)
    (μ : M → TD) (hμ : IsMomentMap ψ w μ) (p : M) :
    (¬ Surjective (mfderiv IE 𝓘(ℝ,TD) μ p : E →L[ℝ] TD)) ↔
      ∃ X : D, X≠0 ∧ ψ.fundamental X p=0 := by
  let A : E →L[ℝ] TD := mfderiv IE 𝓘(ℝ,TD) μ p
  let L := actualMomentAlgebraicDual (D:=D)
  let B : E →ₗ[ℝ] Module.Dual ℝ D := L.toLinearMap.comp A.toLinearMap
  let P := LinearMap.range B
  change (¬ Surjective A) ↔ _
  constructor
  · intro hA
    have hP : P≠⊤ := by
      intro hP
      apply hA
      intro a
      have hL : L a∈P := by rw [hP]; exact Submodule.mem_top
      obtain ⟨v,hv⟩ := hL
      change L (A v)=L a at hv
      exact ⟨v,L.injective hv⟩
    have hQ : P.dualCoannihilator≠⊥ := by
      intro hK
      apply hP
      rw [← Subspace.dualCoannihilator_dualAnnihilator_eq (W:=P),hK,Submodule.dualAnnihilator_bot]
    obtain ⟨X,hX,hX0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hQ
    refine ⟨X,hX0,w.isSymplectic.2.2 p (ψ.fundamental X p) ?_⟩
    intro v
    have hb : B v∈P := LinearMap.mem_range_self B v
    have hh := (Submodule.mem_dualCoannihilator (Φ:=P) X).mp hX (B v) hb
    change (A v) X=0 at hh
    exact (hμ.hamiltonian X p v).symm.trans
      ((actual_moment_height_derivative_eval ψ w μ hμ X p v).trans hh)
  · rintro ⟨X,hX,hF⟩ hA
    apply hX
    apply (Module.forall_dual_apply_eq_zero_iff ℝ X).mp
    intro l
    obtain ⟨v,hv⟩ := hA (L.symm l)
    have h0 := hμ.hamiltonian X p v
    rw [hF] at h0
    calc
      l X = L (L.symm l) X := by rw [L.apply_symm_apply]
      _ = (A v) X := congrArg (fun a : TD => a X) hv.symm
      _ = (mfderiv IE 𝓘(ℝ,ℝ) (fun q => μ q X) p : E→L[ℝ]ℝ) v :=
        (actual_moment_height_derivative_eval ψ w μ hμ X p v).symm
      _ = 0 := h0.trans ((w.form p).map_coord_zero (i:=0) rfl)
end Arbitrary

variable {I : Type} {E M : Type*} [Fintype I]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
local notation "D" => CircleProductModel I
local notation "T" => (I→Circle)
local notation "IT" => 𝓘(ℝ,D)
local notation "IE" => 𝓘(ℝ,E)
local notation "IR" => 𝓘(ℝ,ℝ)
local notation "TD" => (CircleProductModel I →L[ℝ] ℝ)
local instance cyclicCensusStockAtlas : ChartedSpace (CircleProductModel I) (I→Circle) :=
  standardCircleProductChartedSpace I

/-- Zero velocity of the original orbit at one point, not a
supposed zero generator everywhere. Its zero one-parameter orbit
velocity propagates using the ORIGINAL action at that point. -/
theorem actual_stock_one_point_jet_iff_period_line_fixed
    (ψ : SmoothAction D T E M) (v : I→ℝ) (p : M) :
    ψ.fundamental (actualStockPeriodExponentialJet v) p=0 ↔
      ∀ t : ℝ, ψ.action (actualTorusPeriodization (t•v)) p=p := by
  let γ : ℝ→T := fun t => actualTorusPeriodization (t•v)
  let c : ℝ→M := fun t => ψ.action (γ t) p
  have hγ : ContMDiff IR IT ∞ γ :=
    (actualStockPeriodExp_native_smooth (K:=I)).comp (contDiff_id.smul contDiff_const).contMDiff
  have h0 : γ 0=1 := by
    change actualTorusPeriodization ((0:ℝ)•v)=1
    rw [zero_smul,actualTorusPeriodization_zero]
  have hc : ContMDiff IR IE ∞ c := ψ.smooth.comp (hγ.prodMk contMDiff_const)
  have hAdd (t s : ℝ) : γ (t+s)=γ t*γ s := by
    change actualTorusPeriodization ((t+s)•v)=actualTorusPeriodization (t•v)*actualTorusPeriodization (s•v)
    rw [add_smul,actualTorusPeriodization_add]
  constructor
  · intro h t
    have hJ := actual_stock_orbit_period_line_initial_jet ψ v p
    rw [h,ContinuousLinearMap.toSpanSingleton_zero] at hJ
    have hD (s : ℝ) : (mfderiv IR IE c s : ℝ→L[ℝ]E)=0 := by
      let a : ℝ→ℝ := fun t => t-s
      let Q : M→M := fun q => ψ.action (γ s) q
      have ha : HasMFDerivAt IR IR a s (ContinuousLinearMap.id ℝ ℝ) :=
        ((hasFDerivAt_id s).sub_const s).hasMFDerivAt
      have hQ : ContMDiff IE IE ∞ Q := ψ.smooth.comp (contMDiff_const.prodMk contMDiff_id)
      have hJ' : HasMFDerivAt IR IE c (a s) 0 := by
        change HasMFDerivAt IR IE c (s-s) 0
        rwa [sub_self]
      have hEq : Q ∘ c ∘ a = c := by
        funext t
        change ψ.action (γ s) (ψ.action (γ (t-s)) p)=ψ.action (γ t) p
        rw [←ψ.mul,←hAdd,add_comm s (t-s),sub_add_cancel]
      have hComp := ((hQ.mdifferentiableAt (x:=c (a s)) (by simp)).hasMFDerivAt.comp (a s) hJ').comp s ha
      have hComp' : HasMFDerivAt IR IE (Q ∘ c ∘ a) s
          (((mfderiv IE IE Q (c (a s)) : E→L[ℝ] E).comp (0 : ℝ→L[ℝ] E)).comp
            (ContinuousLinearMap.id ℝ ℝ)) := hComp
      rw [hEq,ContinuousLinearMap.comp_zero] at hComp'
      exact hComp'.mfderiv.trans (ContinuousLinearMap.comp_id (0:ℝ→L[ℝ]E))
    have hc0 : c 0=p := by change ψ.action (γ 0) p=p; rw [h0,ψ.one]
    exact ((native_zero_derivative_locallyConstant c hc hD).apply_eq_of_preconnectedSpace t 0).trans hc0
  · intro h
    have he : (fun t : ℝ => ψ.action (actualTorusPeriodization (t•v)) p) = fun _ : ℝ => p :=
      funext h
    have hh := (actual_stock_orbit_period_line_initial_jet ψ v p).mfderiv
    rw [he,mfderiv_const] at hh
    have heq := DFunLike.congr_fun hh (1:ℝ)
    change (0:E)=(1:ℝ)•ψ.fundamental (actualStockPeriodExponentialJet v) p at heq
    rw [one_smul] at heq
    exact heq.symm

private theorem actual_stock_nonzero_native_point_jet_nondiscrete
    (ψ : SmoothAction D T E M) (p : M) (X : D) (hX : X≠0) (hF : ψ.fundamental X p=0) :
    ¬DiscreteTopology (ψ.stabilizer p) := by
  obtain ⟨v,rfl⟩ := (actualStockPeriodExponentialJet_bijective (K:=I)).2 X
  have hLine := (actual_stock_one_point_jet_iff_period_line_fixed ψ v p).mp hF
  intro hDisc
  letI : DiscreteTopology (ψ.stabilizer p) := hDisc
  let γ : ℝ → ψ.stabilizer p := fun t => ⟨actualTorusPeriodization (t•v),hLine t⟩
  have hc : Continuous γ :=
    (actualTorusPeriodization_continuous.comp (continuous_id.smul continuous_const)).subtype_mk _
  have hSub := (isPreconnected_range hc).subsingleton
  have hEq : (fun t : ℝ => actualTorusPeriodization (t•v))=fun _ : ℝ => (1:T) := by
    funext t
    have h := congrArg Subtype.val (hSub (mem_range_self t) (mem_range_self 0))
    simpa only [γ,zero_smul,actualTorusPeriodization_zero] using h
  have hJ := (actualStockPeriodLine_hasMFDerivAt v).mfderiv
  rw [hEq,mfderiv_const] at hJ
  have hv := DFunLike.congr_fun hJ (1:ℝ)
  change (0:D)=(1:ℝ)•actualStockPeriodExponentialJet v at hv
  rw [one_smul] at hv
  exact hX hv.symm

variable [FiniteDimensional ℝ E] [T2Space M]

/-- EXACT whole integer-circle criterion for an actual critical
moment point. The point stabilizer itself is never assumed finite. -/
theorem actual_stock_moment_rankloss_iff_whole_lattice_circle_fixed
    (ψ : SmoothAction D T E M) (w : SymplecticForm E M)
    (μ : M→TD) (hμ : IsMomentMap ψ w μ) (p : M) :
    (¬Surjective (mfderiv IE 𝓘(ℝ,TD) μ p : E→L[ℝ] TD)) ↔
      ∃ k : I→ℤ, k≠0 ∧ ∀ z : Circle, ψ.action (fun i => z^(k i)) p=p := by
  rw [actual_pointwise_moment_rankloss_iff_nonzero_fundamental_zero ψ w μ hμ p]
  constructor
  · rintro ⟨X,hX,hF⟩
    have hc : Continuous (fun g : T => ψ.action g p) :=
      (ψ.smooth.comp (contMDiff_id.prodMk contMDiff_const)).continuous
    have hS : IsClosed (ψ.stabilizer p : Set T) := isClosed_eq hc continuous_const
    exact actual_closed_nondiscrete_torus_subgroup_contains_integer_circle (ψ.stabilizer p) hS
      (actual_stock_nonzero_native_point_jet_nondiscrete ψ p X hX hF)
  · rintro ⟨k,hk,hAll⟩
    let v := realIntegerLatticePoint k
    let X := actualStockPeriodExponentialJet v
    have hX : X≠0 := by
      intro h
      have hv : v=0 := (actualStockPeriodExponentialJet_bijective (K:=I)).1
        (h.trans (map_zero (actualStockPeriodExponentialJet (K:=I))).symm)
      apply hk
      funext i
      have hi : (k i:ℝ)=0 := congrFun hv i
      exact_mod_cast hi
    refine ⟨X,hX,(actual_stock_one_point_jet_iff_period_line_fixed ψ v p).mpr ?_⟩
    intro t
    rw [actual_integer_line_periodization_eq_signed_powers]
    exact hAll (periodOneCircle t)

/-- The actual countable census indexes nontrivial actions, not
merely nonidentity elements of an ambient torus with a finite kernel. -/
def actualRationalCriticalCensusIndex (ψ : SmoothAction D T E M) :=
  {kq : (I→ℤ) × ℚ // actualRationalLatticeTurn kq.1 kq.2 ∉ actualGlobalSmoothActionKernel ψ}

instance actualRationalCriticalCensusCountable (ψ : SmoothAction D T E M) :
    Countable (actualRationalCriticalCensusIndex ψ) := by
  unfold actualRationalCriticalCensusIndex
  infer_instance

/-- Every actual critical point is fixed by one member of the
countable genuinely moving periodic census. The converse is NOT
asserted: a regular point can have a nontrivial finite stabilizer. -/
theorem actual_stock_critical_source_subset_rational_periodic_fixers
    (ψ : SmoothAction D T E M) (w : SymplecticForm E M)
    (μ : M→TD) (hμ : IsMomentMap ψ w μ) (hFin : Finite (actualGlobalSmoothActionKernel ψ)) :
    {p | ¬Surjective (mfderiv IE 𝓘(ℝ,TD) μ p : E→L[ℝ] TD)} ⊆
      ⋃ kq : actualRationalCriticalCensusIndex ψ,
        {p | ψ.action (actualRationalLatticeTurn kq.1.1 kq.1.2) p=p} := by
  intro p hp
  obtain ⟨k,hk,hAll⟩ := (actual_stock_moment_rankloss_iff_whole_lattice_circle_fixed ψ w μ hμ p).mp hp
  obtain ⟨_,q,_,_,hOut⟩ :=
    actual_integer_line_rational_turn_outside_finite_subgroup (actualGlobalSmoothActionKernel ψ) hFin k hk
  refine mem_iUnion.mpr ⟨⟨(k,q),hOut⟩,?_⟩
  change ψ.action (actualTorusPeriodization ((q:ℝ)•realIntegerLatticePoint k)) p=p
  rw [actual_integer_line_periodization_eq_signed_powers]
  exact hAll (periodOneCircle (q:ℝ))

#print axioms actual_pointwise_moment_rankloss_iff_nonzero_fundamental_zero
#print axioms actual_stock_one_point_jet_iff_period_line_fixed
#print axioms actual_stock_moment_rankloss_iff_whole_lattice_circle_fixed
#print axioms actual_stock_critical_source_subset_rational_periodic_fixers
end CannasHarness.Smooth.Ch30FiniteCyclicNull
