import CannasHarness.Chapter30ActualRationalTorusCriticalCensus
import CannasHarness.Chapter28ActualOriginalStockAmbientBochner
import Mathlib.Topology.LocallyConstant.Basic

/-! Cannas §30.1 b009, an actual ingredient for the complement of
the regular-value locus. Every lattice one-parameter subgroup
is restricted as its genuine smooth monomial circle action.
The original height is locally constant on the literal fixed
locus and has countable range even without compactness. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4200000
noncomputable section
open Set Function Filter Topology Manifold
open scoped ContDiff Manifold
namespace CannasHarness.Smooth.Ch30CriticalTarget
open Ch27ClosedLiftLattice Ch27GeneralConvexity Ch27IntegerSubtorus
open Ch30FiniteCyclicNull
open CannasHarness.Chapter28ActualStockPeriodOneCircleRestriction
open CannasHarness.Chapter28ActualStockPeriodExponentialJet
open CannasHarness.Chapter28ActualOriginalStockAmbientLinearization
open CannasHarness.Chapter28ActualOriginalStockAmbientBochner
open CannasHarness.Chapter29StandardCircleProductManifold

variable {K E M : Type} [Fintype K] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M]
local notation "D" => CircleProductModel K
local notation "G" => (K→Circle)
local notation "TD" => (D→L[ℝ]ℝ)
local notation "D₁" => CircleProductModel (Fin 1)
local notation "G₁" => (Fin 1→Circle)
local notation "IE" => 𝓘(ℝ,E)
local notation "IR" => 𝓘(ℝ,ℝ)
local instance originalWallStockAtlas : ChartedSpace D G := standardCircleProductChartedSpace K
local instance originalWallCircleAtlas : ChartedSpace D₁ G₁ := standardCircleProductChartedSpace (Fin 1)

def actualWallLatticeCircleAction (ψ : SmoothAction D G E M) (k : K→ℤ) :
    SmoothAction D₁ G₁ E M where
  action g p := ψ.action (actualStockIntegerCircle k g) p
  one p := by rw [map_one,ψ.one]
  mul g h p := by rw [map_mul,ψ.mul]
  smooth := ψ.smooth.comp (((actualStockIntegerCircle_smooth k).comp contMDiff_fst).prodMk contMDiff_snd)

theorem actual_wall_monomial_circle_apply (k : K→ℤ) (g : G₁) (i : K) :
    actualStockIntegerCircle k g i=(g 0)^(k i) := by
  change (∏ j : Fin 1,(g j)^(k i))=_
  rw [Fin.prod_univ_one]

def actualWallLatticeGenerator (k : K→ℤ) : D :=
  actualStockPeriodExponentialJet (realIntegerLatticePoint k)

theorem actual_wall_lattice_generator_ne_zero (k : K→ℤ) (hk : k≠0) :
    actualWallLatticeGenerator k≠0 := by
  intro h
  have hh : actualStockPeriodExponentialJet (realIntegerLatticePoint k)=
      actualStockPeriodExponentialJet (0:K→ℝ) :=
    h.trans (map_zero _).symm
  have he := actualStockPeriodExponentialJet_bijective.1 hh
  apply hk
  funext i
  have hi : (k i:ℝ)=0 := congrFun he i
  exact_mod_cast hi

def actualWallLatticeFixed (ψ : SmoothAction D G E M) (k : K→ℤ) : Set M :=
  {p | ∀ g : G₁,(actualWallLatticeCircleAction ψ k).action g p=p}

theorem actual_wall_lattice_fixed_iff_original (ψ : SmoothAction D G E M) (k : K→ℤ) (p : M) :
    p∈actualWallLatticeFixed ψ k ↔ ∀ z : Circle,ψ.action (fun i=>z^(k i)) p=p := by
  constructor
  · intro h z
    have he : actualStockIntegerCircle k (fun _=>z)=(fun i=>z^(k i)) :=
      funext (actual_wall_monomial_circle_apply k _)
    have hh := h (fun _=>z)
    change ψ.action (actualStockIntegerCircle k (fun _=>z)) p=p at hh
    exact he ▸ hh
  · intro h g
    change ψ.action (actualStockIntegerCircle k g) p=p
    rw [show actualStockIntegerCircle k g=(fun i=>(g 0)^(k i)) from
      funext (actual_wall_monomial_circle_apply k g)]
    exact h (g 0)

def actualWallLatticeHeight (μ : M→TD) (k : K→ℤ) (p : M) : ℝ :=
  μ p (actualWallLatticeGenerator k)

section Native
variable [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ,E) ∞ M]
variable (ψ : SmoothAction (CircleProductModel K) (K→Circle) E M)
  (w : SymplecticForm E M) (μ : M→(CircleProductModel K→L[ℝ]ℝ))

theorem actual_wall_lattice_height_derivative_zero : IsMomentMap ψ w μ →
    ∀ (k : K→ℤ) (p : M), p∈actualWallLatticeFixed ψ k →
    (show E→L[ℝ]ℝ from mfderiv IE IR (actualWallLatticeHeight μ k) p)=0 := by
  intro hμ k p hp
  let X := actualWallLatticeGenerator k
  have hFix := (actual_wall_lattice_fixed_iff_original ψ k p).mp hp
  have hJ : ψ.fundamental X p=0 :=
    (actual_stock_one_point_jet_iff_period_line_fixed ψ (realIntegerLatticePoint k) p).mpr (by
      intro t
      rw [actual_integer_line_periodization_eq_signed_powers]
      exact hFix (periodOneCircle t))
  apply ContinuousLinearMap.ext
  intro v
  have he := hμ.hamiltonian X p v
  rw [hJ] at he
  exact he.trans ((w.form p).map_coord_zero (i:=0) rfl)

/-- On a filled ball of the true linear fixed subspace, the
actual differential is zero. This yields local constancy on
the original fixed locus, not on a substitute set. -/
theorem actual_wall_lattice_height_locally_constant : IsMomentMap ψ w μ → ∀ k : K→ℤ,
    IsLocallyConstant (fun p : actualWallLatticeFixed ψ k=>actualWallLatticeHeight μ k p.val) := by
  intro hμ k
  apply (IsLocallyConstant.iff_exists_open _).mpr
  intro p
  let ψk := actualWallLatticeCircleAction ψ k
  have hp : ∀ g : G₁,ψk.action g p.val=p.val := p.property
  obtain ⟨C,hpc,hc0,_hd,hEq⟩ := exists_actualOriginalStockAmbientBochnerChart ψk p.val hp
  let F : Submodule ℝ E := ⨅ g : G₁,LinearMap.ker
    ((actualStockOriginalTangentEquiv ψk p.val hp g).toLinearEquiv.toLinearMap-LinearMap.id)
  have hF (v : E) : v∈F ↔ ∀ g : G₁,actualStockOriginalTangentEquiv ψk p.val hp g v=v := by
    simp only [F,Submodule.mem_iInf,LinearMap.mem_ker,LinearMap.sub_apply,LinearMap.id_apply,
      LinearEquiv.coe_coe,ContinuousLinearEquiv.coe_toLinearEquiv,sub_eq_zero]
  have hCrit (q : M) (hq : q∈C.source) :
      q∈actualWallLatticeFixed ψ k ↔ C q∈F := by
    rw [hF]
    constructor
    · intro hh g
      exact ((hh g) ▸ (hEq q hq g).2).symm
    · intro hh g
      have h := hEq q hq g
      exact C.injOn h.1 hq (h.2.trans (hh g))
  have h0 : (0:E)∈C.target := hc0 ▸ C.map_source hpc
  obtain ⟨r,hr,hBall⟩ := Metric.mem_nhds_iff.mp (C.open_target.mem_nhds h0)
  let j : F→L[ℝ]E := F.subtypeL
  let U := Metric.ball (0:F) r
  let f := actualWallLatticeHeight μ k
  let g : F→ℝ := fun v=>f (C.symm (j v))
  have hf : ContMDiff IE IR ∞ f := hμ.smooth.clm_apply contMDiff_const
  have hG (v : F) (hv : v∈U) : HasFDerivAt g (0:F→L[ℝ]ℝ) v := by
    have hvE : j v∈C.target := hBall hv
    have hFix : C.symm (j v)∈actualWallLatticeFixed ψ k :=
      (hCrit _ (C.map_target hvE)).mpr ((C.right_inv hvE).symm ▸ v.property)
    let d : E→L[ℝ]ℝ := mfderiv IE IR f (C.symm (j v))
    let c : E→L[ℝ]E := mfderiv IE IE C.symm (j v)
    have hC : HasMFDerivAt IE IE C.symm (j v) c :=
      (((C.symm.contMDiffOn).contMDiffAt (C.open_target.mem_nhds hvE)).mdifferentiableAt
        (by simp)).hasMFDerivAt
    have hD : HasMFDerivAt IE IR f (C.symm (j v)) d :=
      (hf.mdifferentiableAt (x:=C.symm (j v)) (by simp)).hasMFDerivAt
    have hj : HasMFDerivAt 𝓘(ℝ,F) IE (j : F→E) v j := j.hasFDerivAt.hasMFDerivAt
    have hcj : HasMFDerivAt 𝓘(ℝ,F) IE ((C.symm : E→M) ∘ j) v (c.comp j) :=
      hC.comp v hj
    have hdj : HasMFDerivAt 𝓘(ℝ,F) IR (f ∘ (C.symm : E→M) ∘ j) v (d.comp (c.comp j)) :=
      hD.comp v hcj
    have h : HasFDerivAt g (d.comp (c.comp j)) v := hdj.hasFDerivAt
    have h0' : d=0 := actual_wall_lattice_height_derivative_zero ψ w μ hμ k _ hFix
    rwa [h0',ContinuousLinearMap.zero_comp] at h
  have hGconst (v : F) (hv : v∈U) : g v=g 0 :=
    (convex_ball (0:F) r).is_const_of_fderivWithin_eq_zero
      (fun t ht=>(hG t ht).differentiableAt.differentiableWithinAt)
      (fun t ht=>(hG t ht).hasFDerivWithinAt.fderivWithin (Metric.isOpen_ball.uniqueDiffWithinAt ht))
      hv (Metric.mem_ball_self hr)
  let V := C.source∩C ⁻¹' Metric.ball (0:E) r
  have hV : IsOpen V :=
    C.contMDiffOn.continuousOn.isOpen_inter_preimage C.open_source Metric.isOpen_ball
  have hpV : p.val∈V := ⟨hpc,by change C p.val∈Metric.ball (0:E) r; rw [hc0]; exact Metric.mem_ball_self hr⟩
  refine ⟨Subtype.val ⁻¹' V,hV.preimage continuous_subtype_val,hpV,?_⟩
  intro q hq
  let y : F := ⟨C q.val,(hCrit q.val hq.1).mp q.property⟩
  have hy : y∈U := hq.2
  have he := hGconst y hy
  change f (C.symm (C q.val))=f (C.symm 0) at he
  have hP : C.symm 0=p.val := hc0 ▸ C.left_inv hpc
  have hq' : f (C.symm (C q.val))=f q.val := congrArg f (C.left_inv hq.1)
  exact hq'.symm.trans (he.trans (congrArg f hP))

end Native

/-- A countable subcover of the literal open fibers gives a
countable set of values; a compact domain is not required. -/
private theorem countable_range_of_lindelof_locally_constant {X Y : Type*}
    [TopologicalSpace X] [LindelofSpace X] (f : X→Y) (hf : IsLocallyConstant f) :
    (range f).Countable := by
  let A := range f
  let U (y : A) := f ⁻¹' {y.val}
  have hO (y : A) : IsOpen (U y) := hf.isOpen_fiber y.val
  have hC : (univ:Set X)⊆⋃ y : A,U y := fun x _=>
    mem_iUnion.mpr ⟨⟨f x,mem_range_self x⟩,rfl⟩
  obtain ⟨s,hs,hS⟩ := (isLindelof_univ : IsLindelof (univ:Set X)).elim_countable_subcover U hO hC
  apply (hs.image Subtype.val).mono
  rintro y ⟨x,rfl⟩
  obtain ⟨z,hz⟩ := mem_iUnion.mp (hS (mem_univ x))
  obtain ⟨hzS,hx⟩ := mem_iUnion.mp hz
  exact ⟨z,hzS,(show f x=z.val from hx).symm⟩

def actualWallLatticeHeights (ψ : SmoothAction D G E M) (μ : M→TD) (k : K→ℤ) : Set ℝ :=
  range (fun p : actualWallLatticeFixed ψ k=>actualWallLatticeHeight μ k p.val)

theorem actual_wall_lattice_heights_countable [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ,E) ∞ M]
    [SecondCountableTopology M] (ψ : SmoothAction D G E M) (w : SymplecticForm E M)
    (μ : M→TD) (hμ : IsMomentMap ψ w μ) (k : K→ℤ) :
    (actualWallLatticeHeights ψ μ k).Countable :=
  countable_range_of_lindelof_locally_constant _ (actual_wall_lattice_height_locally_constant ψ w μ hμ k)

#print axioms actualWallLatticeCircleAction
#print axioms actual_wall_lattice_fixed_iff_original
#print axioms actual_wall_lattice_generator_ne_zero
#print axioms actual_wall_lattice_height_derivative_zero
#print axioms actual_wall_lattice_height_locally_constant
#print axioms actual_wall_lattice_heights_countable
end CannasHarness.Smooth.Ch30CriticalTarget
