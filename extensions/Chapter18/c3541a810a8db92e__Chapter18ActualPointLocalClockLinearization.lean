import CannasHarness.Chapter18ActualPointLocalDarbouxOriginalClocks

/-! Literal identification of the angle directions with the original
Hamiltonian vector fields. Straight translation of one angle is the
original clock for every time in a connected segment staying in the
actual Darboux chart. This does not extend the segment or imply
completeness, global angle periods, or a saturated noncompact leaf. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 18000000
noncomputable section
open Set Function Filter Topology TopologicalSpace ChartedSpace Manifold
open scoped ContDiff Manifold BigOperators
namespace CannasHarness.Smooth.Ch18JointRegular
open Ch06ActualTimeFlow

variable {n : ℕ} {E M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M]
  [FiniteDimensional ℝ E]
local notation "IM" => 𝓘(ℝ,E)
local notation "IR" => 𝓘(ℝ,ℝ)
local notation "Y" => (Fin n→ℝ)
local notation "Z" => ((Fin n→ℝ)×(Fin n→ℝ))
local notation "IZ" => 𝓘(ℝ,((Fin n→ℝ)×(Fin n→ℝ)))

namespace ActualJointHamiltonianData
variable (H : ActualJointHamiltonianData n E M)
omit [T2Space M] in
theorem actualOriginalPointDarboux_angle_vector
    (e : PartialDiffeomorph IZ IM Z M ∞)
    (hF : ∀ z : Z, z∈(e.toPartialEquiv.source : Set Z) → actualJointIntegralMap H.f ((e : Z→M) z)=z.1)
    (hΩ : ∀ z : Z, z∈(e.toPartialEquiv.source : Set Z) →
      (show Z[⋀^Fin 2]→L[ℝ]ℝ from Form.pullback (E:=Z) (F:=E) (e : Z→M) H.form.form z)=
        ∑ i : Fin n, realCovectorWedge (actualTimeCoordinateCLM i) (actualBaseCoordinateCLM i))
    (i : Fin n) (z : Z) (hz : z∈(e.toPartialEquiv.source : Set Z)) :
    mfderiv IZ IM e z (0,Pi.single i (1:ℝ))=(H.field i).atPoint (e z) := by
  let L : Z→L[ℝ]E := mfderiv IZ IM e z
  let a : Z := (0,Pi.single i (1:ℝ))
  have hE := e.isLocalDiffeomorphAt IZ IM ∞ hz
  have hSurj : Surjective L := (hE.mfderivToContinuousLinearEquiv (by simp)).surjective
  have hg : H.f i ∘ (e : Z→M) =ᶠ[𝓝 z] (actualBaseCoordinateCLM i : Z→ℝ) := by
    apply Filter.eventuallyEq_of_mem (e.open_source.mem_nhds hz)
    intro q hq
    exact congrFun (hF q hq) i
  have hd := mfderiv_comp z ((H.hamiltonian i).1.mdifferentiableAt (by simp))
    (hE.mdifferentiableAt (by simp))
  rw [hg.mfderiv_eq,(actualBaseCoordinateCLM i).hasFDerivAt.hasMFDerivAt.mfderiv] at hd
  change L a=(H.field i).atPoint (e z)
  rw [H.field_original]
  apply actualJointHamiltonianVector_unique H.form (H.f i) (e z)
  intro v
  obtain ⟨w,rfl⟩ := hSurj v
  have hω := DFunLike.congr_fun (hΩ z hz) (![a,w]:Fin 2→Z)
  change Form.eval₂ (Form.pullback (E:=Z) (F:=E) (e : Z→M) H.form.form) z a w = _ at hω
  rw [actualCompactPeriod_pullback_eval₂,ContinuousAlternatingMap.sum_apply] at hω
  simp only [realCovectorWedge_eval] at hω
  change Form.eval₂ H.form.form (e z) (L a) (L w) =
    ∑ j : Fin n, ((Pi.single i (1:ℝ) : Y) j*w.1 j-w.2 j*(0:Y) j) at hω
  have hSum : (∑ j : Fin n, (Pi.single i (1:ℝ) : Y) j*w.1 j)=w.1 i := by
    classical
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hji
      simp [Pi.single_eq_of_ne hji]
    · simp
  simp only [Pi.zero_apply,mul_zero,sub_zero,hSum] at hω
  exact hω.trans (DFunLike.congr_fun hd w)

theorem actualOriginalPointDarboux_linear_clock_segment
    (e : PartialDiffeomorph IZ IM Z M ∞)
    (hF : ∀ z : Z, z∈(e.toPartialEquiv.source : Set Z) → actualJointIntegralMap H.f ((e : Z→M) z)=z.1)
    (hΩ : ∀ z : Z, z∈(e.toPartialEquiv.source : Set Z) →
      (show Z[⋀^Fin 2]→L[ℝ]ℝ from Form.pullback (E:=Z) (F:=E) (e : Z→M) H.form.form z)=
        ∑ i : Fin n, realCovectorWedge (actualTimeCoordinateCLM i) (actualBaseCoordinateCLM i))
    (i : Fin n) (z : Z) (J : Set ℝ) (hJ : IsOpen J) (hJC : OrdConnected J)
    (h0 : (0:ℝ)∈J) (hStay : ∀ t∈J, (z.1,z.2+Pi.single i t)∈(e.toPartialEquiv.source : Set Z)) :
    ∀ t∈J, t∈H.domain i (e z) ∧ H.clock i t (e z)=e (z.1,z.2+Pi.single i t) := by
  let T : ℝ→L[ℝ]Z := (ContinuousLinearMap.inr ℝ Y Y).comp
    (ContinuousLinearMap.single (R:=ℝ) (φ:=fun _ : Fin n=>ℝ) i)
  let q : ℝ→Z := fun t => (z.1,z.2+Pi.single i t)
  let γ : ℝ→M := e ∘ q
  have hLine : (fun t : ℝ=>z+T t)=q := by
    funext t
    exact Prod.ext (add_zero _) rfl
  have hsol : ActualTimeSolutionOn (H.stationary i) J γ := by
    intro t ht
    have hq : HasMFDerivAt IR IZ q t T := by
      rw [←hLine]
      exact (T.hasFDerivAt.const_add z).hasMFDerivAt
    have heD : MDifferentiableAt IZ IM (e : Z→M) (q t) := e.mdifferentiableAt (by simp) (hStay t ht)
    apply (heD.hasMFDerivAt.comp t hq).congr_mfderiv
    apply ContinuousLinearMap.ext
    intro step
    let u : ℝ := step
    let L : Z→L[ℝ]E := mfderiv IZ IM e (q t)
    have hu : T u=u • T 1 := by rw [←map_smul,smul_eq_mul,mul_one]
    change L (T u)=u • (H.field i).atPoint (e (q t))
    rw [hu,map_smul]
    exact congrArg (u • ·) (H.actualOriginalPointDarboux_angle_vector e hF hΩ i (q t) (hStay t ht))
  have hγ0 : γ 0=e z := by
    have hq0 : q 0=z := by simp [q]
    exact congrArg (e : Z→M) hq0
  have h := actualMaximalTimeEval_extends (H.stationary_smooth i) hJ hJC h0 γ hsol hγ0
  exact fun t ht => ⟨h.1 ht,h.2 ht⟩

end ActualJointHamiltonianData

#print axioms ActualJointHamiltonianData.actualOriginalPointDarboux_angle_vector
#print axioms ActualJointHamiltonianData.actualOriginalPointDarboux_linear_clock_segment
end CannasHarness.Smooth.Ch18JointRegular
