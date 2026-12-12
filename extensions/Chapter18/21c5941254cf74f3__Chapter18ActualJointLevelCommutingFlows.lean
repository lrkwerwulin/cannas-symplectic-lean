import CannasHarness.Chapter18ActualJointLevelMaximalHamiltonianFlow
import CannasHarness.Chapter03NativeZeroFormExactDifferential

/-! At any finite real time on the original level, the original
ambient flow is symplectic near the starting point, using an open
rectangle around the compact interval of admissible times. First
integrals and symplecticity then imply actual transport of the other
Hamiltonian fields. Real native ODE uniqueness gives commutativity. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 7500000
noncomputable section
open Set Filter Function Topology ChartedSpace Manifold Bundle
open scoped ContDiff Manifold
namespace CannasHarness.Smooth.Ch18JointRegular
open Ch06ActualTimeFlow Ch18ActualFlowPreservation Ch03DeRhamOne

variable {n : ℕ} {E M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M]
  [FiniteDimensional ℝ E]
local notation "IM" => 𝓘(ℝ,E)
local notation "IR" => 𝓘(ℝ,ℝ)
local notation "Y" => (Fin n → ℝ)

namespace ActualJointHamiltonianData
variable (H : ActualJointHamiltonianData n E M)

omit [T2Space M] in
theorem contraction_exact (i : Fin n) :
    actualOriginalLeftContraction H.form (H.field i).atPoint =
      Form.exteriorDerivative (nativeScalarPotentialZeroForm (E := E) (H.f i)) := by
  funext p
  apply ContinuousAlternatingMap.ext
  intro v
  rw [native_scalar_potential_zero_form_exteriorDerivative_apply _ (H.hamiltonian i).1]
  have he : v = ![v 0] := by
    funext j
    fin_cases j
    rfl
  rw [he]
  exact (actualOriginalLeftContraction_eval H.form (H.field i).atPoint p (v 0)).trans
    ((H.hamiltonian i).2 p (v 0))

/-- The fixed-time map is symplectic at every original point on the
complete level, using an ambient neighborhood (not the zero form of
the Lagrangian level). No off-level completeness is assumed. -/
theorem clock_preserves_at_level {c : Y} (hc : H.CompleteOnLevel c)
    (i : Fin n) (t : ℝ) (p : H.level c) :
    Form.pullback (H.clock i t) H.form.form p.val = H.form.form p.val := by
  let b := |t| + 1
  let T := Ioo (-b) b
  have ht : t ∈ T := abs_lt.mp (by dsimp [b]; linarith)
  have h0 : (0:ℝ) ∈ T := by
    have hb : 0 < b := by dsimp [b]; positivity
    exact ⟨by linarith,hb⟩
  let K := Icc (-b) b
  have hpK : K ×ˢ ({p.val} : Set M) ⊆ H.domainSet i := by
    rintro ⟨r,p'⟩ ⟨_,hp'⟩
    have hx : p' = p.val := mem_singleton_iff.mp hp'
    subst p'
    change r ∈ H.domain i p.val
    rw [H.clock_complete hc i p]
    exact mem_univ _
  obtain ⟨U,V,_,hV,hKU,hpV,hUV⟩ :=
    generalized_tube_lemma (isCompact_Icc : IsCompact K) isCompact_singleton
      (H.clock_open_smooth i).1 hpK
  have hp : p.val ∈ V := hpV (mem_singleton _)
  have hT : T ×ˢ V ⊆ H.domainSet i := fun z hz => hUV ⟨hKU (Ioo_subset_Icc_self hz.1),hz.2⟩
  let Φ : ℝ × M → M := fun z => H.clock i z.1 z.2
  have hΦ : ActualOriginalLocalFlowOn (H.field i).atPoint Φ T V :=
    ⟨isOpen_Ioo,hV,h0,(H.clock_open_smooth i).2.mono hT,fun x _ => H.clock_zero i x,
      fun s hs x hx => H.clock_ode i x (hT (show (s,x) ∈ T ×ˢ V from ⟨hs,hx⟩))⟩
  have hH := native_scalar_potential_zero_form_isSmooth (H.f i) (H.hamiltonian i).1
  have hm := Ch16LocalExteriorCalculus.exteriorDerivative_isSmooth _ hH
  have hclosed := Ch16LocalExteriorCalculus.exteriorDerivative_isClosed _ hH
  exact actual_closed_contraction_preserves_original_local_flow H.form hΦ isPreconnected_Ioo
    (H.contraction_exact i ▸ hm) (H.contraction_exact i ▸ hclosed) t ht p.val hp

theorem clock_native_diffeomorphAt {c : Y} (hc : H.CompleteOnLevel c)
    (i : Fin n) (t : ℝ) (p : H.level c) : IsLocalDiffeomorphAt IM IM ∞ (H.clock i t) p.val := by
  let φ := actualMaximalTimeFlowPartialDiffeomorph (H.stationary_smooth i) t 0
  have hp : p.val ∈ φ.source := by
    change t ∈ H.domain i p.val
    rw [H.clock_complete hc i p]
    exact mem_univ _
  exact φ.isLocalDiffeomorphAt IM IM ∞ hp

/-- Transport the actual other Hamiltonian field by the derivative of
the actual ambient clock map. Use original global involution through
conservation on an ambient neighborhood, not merely on the fiber. -/
theorem clock_pushes_other_field {c : Y} (hc : H.CompleteOnLevel c) (i j : Fin n)
    (t : ℝ) (p : H.level c) :
    mfderiv IM IM (H.clock i t) p.val ((H.field j).atPoint p.val) =
      (H.field j).atPoint (H.clock i t p.val) := by
  let φ := H.clock i t
  let L := mfderiv IM IM φ p.val
  let y := φ p.val
  have hφ := H.clock_native_diffeomorphAt hc i t p
  let e := hφ.mfderivToContinuousLinearEquiv (by simp)
  have hS : Surjective L := e.surjective
  have he : H.f j ∘ φ =ᶠ[𝓝 p.val] H.f j := by
    have hO : IsOpen {x : M | t ∈ H.domain i x} :=
      (H.clock_open_smooth i).1.preimage (continuous_const.prodMk continuous_id)
    have hp : p.val ∈ {x : M | t ∈ H.domain i x} := by
      change t ∈ H.domain i p.val
      rw [H.clock_complete hc i p]
      exact mem_univ _
    filter_upwards [hO.mem_nhds hp] with q hq
    exact H.clock_integral i j q hq
  have hD := mfderiv_comp p.val ((H.hamiltonian j).1.mdifferentiableAt (by simp))
    (hφ.mdifferentiableAt (by simp))
  rw [he.mfderiv_eq] at hD
  change L ((H.field j).atPoint p.val) = (H.field j).atPoint y
  rw [H.field_original j y]
  apply actualJointHamiltonianVector_unique H.form (H.f j) y
  intro v
  obtain ⟨u,rfl⟩ := hS v
  have hP := H.clock_preserves_at_level hc i t p
  have hω : Form.eval₂ H.form.form y (L ((H.field j).atPoint p.val)) (L u) =
      Form.eval₂ H.form.form p.val ((H.field j).atPoint p.val) u := by
    have read := DFunLike.congr_fun hP (![ (H.field j).atPoint p.val,u ] : Fin 2 → E)
    change H.form.form y (L ∘ (![ (H.field j).atPoint p.val,u ] : Fin 2 → E)) =
      Form.eval₂ H.form.form p.val ((H.field j).atPoint p.val) u at read
    rw [← read]
    apply congrArg (H.form.form y)
    funext k
    fin_cases k <;> rfl
  exact hω.trans (((H.hamiltonian j).2 p.val u).trans (DFunLike.congr_fun hD u))

/-- Compare genuine complete curves, without postulating any group law. -/
theorem clockOnLevel_add {c : Y} (hc : H.CompleteOnLevel c) (i : Fin n)
    (s t : ℝ) (p : H.level c) :
    H.clockOnLevel hc i (s+t) p = H.clockOnLevel hc i s (H.clockOnLevel hc i t p) := by
  let q := H.clockOnLevel hc i t p
  let γ : ℝ → M := fun r => H.clock i (r+t) p.val
  have hγ : ActualTimeSolutionOn (H.stationary i) univ γ := by
    intro r _
    have hA : HasMFDerivAt IR IR (fun a : ℝ => a+t) r (ContinuousLinearMap.id ℝ ℝ) :=
      ((hasFDerivAt_id r).add_const t).hasMFDerivAt
    have hB := H.clock_ode i p (H.clock_complete hc i p ▸ mem_univ (r+t))
    apply (hB.comp r hA).congr_mfderiv
    apply ContinuousLinearMap.ext
    intro u
    rfl
  have h0 : γ 0 = q.val := by simp only [γ,zero_add,q]; rfl
  have he := actualMaximalTimeEval_extends (H.stationary_smooth i)
    isOpen_univ ordConnected_univ (mem_univ (0:ℝ)) γ hγ h0
  apply Subtype.ext
  exact (he.2 (mem_univ s)).symm

/-- Pairwise commutation of the literal complete Hamiltonian flows on
the original level, at every signed pair of times. -/
theorem clockOnLevel_commute {c : Y} (hc : H.CompleteOnLevel c) (i j : Fin n)
    (s t : ℝ) (p : H.level c) :
    H.clockOnLevel hc i s (H.clockOnLevel hc j t p) =
      H.clockOnLevel hc j t (H.clockOnLevel hc i s p) := by
  let q := H.clockOnLevel hc i s p
  let γ : ℝ → M := fun r => H.clock i s (H.clock j r p.val)
  have hγ : ActualTimeSolutionOn (H.stationary j) univ γ := by
    intro r _
    let a := H.clockOnLevel hc j r p
    have hB := H.clock_ode j p.val (H.clock_complete hc j p ▸ mem_univ r)
    have hA := ((H.clock_native_diffeomorphAt hc i s a).mdifferentiableAt (by simp)).hasMFDerivAt
    have hC := hA.comp r hB
    apply hC.congr_mfderiv
    apply ContinuousLinearMap.ext
    intro u
    change (mfderiv IM IM (H.clock i s) a.val) (u • (H.field j).atPoint a.val) =
      u • (H.field j).atPoint (H.clock i s a.val)
    rw [map_smul,H.clock_pushes_other_field hc i j s a]
  have h0 : γ 0 = q.val := by rw [show γ 0 = H.clock i s (H.clock j 0 p.val) from rfl,H.clock_zero j p.val]; rfl
  have he := actualMaximalTimeEval_extends (H.stationary_smooth j)
    isOpen_univ ordConnected_univ (mem_univ (0:ℝ)) γ hγ h0
  apply Subtype.ext
  exact (he.2 (mem_univ t)).symm

end ActualJointHamiltonianData
#print axioms ActualJointHamiltonianData.contraction_exact
#print axioms ActualJointHamiltonianData.clock_preserves_at_level
#print axioms ActualJointHamiltonianData.clock_pushes_other_field
#print axioms ActualJointHamiltonianData.clockOnLevel_add
#print axioms ActualJointHamiltonianData.clockOnLevel_commute
end CannasHarness.Smooth.Ch18JointRegular
