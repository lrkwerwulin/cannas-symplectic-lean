import CannasHarness.Chapter06NativeTimeField
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3800000
noncomputable section
open Set Bundle Manifold
open scoped ContDiff Manifold
namespace CannasHarness.Smooth.Ch06ActualTimeFlow
variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
local notation "IE" => 𝓘(ℝ,E)
local notation "IR" => 𝓘(ℝ,ℝ)
local notation "IF" => 𝓘(ℝ,E×ℝ)
def timeLine {D : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
    (v : D) : ℝ →L[ℝ] D := (1 : ℝ→L[ℝ]ℝ).smulRight v
@[simp] theorem timeLine_apply {D : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
    (v : D) (u : ℝ) : timeLine v u=u • v := rfl
omit [IsManifold IE ∞ M] in
def ActualTimeSolutionOn (V : ActualTimeField E M) (I : Set ℝ) (γ : ℝ→M) : Prop :=
  ∀ t∈I, HasMFDerivAt IR IE γ t (timeLine (D:=E) (show E from V t (γ t)))
omit [IsManifold IE ∞ M] in
theorem timeSolution_iff_direction (V : ActualTimeField E M) (I : Set ℝ) (γ : ℝ→M) :
    ActualTimeSolutionOn V I γ ↔ ∀ t∈I,
      MDifferentiableAt IR IE γ t ∧ mfderiv IR IE γ t (1:ℝ)=V t (γ t) := by
  constructor
  · intro h t ht
    refine ⟨(h t ht).mdifferentiableAt,?_⟩
    let L : ℝ→L[ℝ]E := mfderiv IR IE γ t
    let v : E := V t (γ t)
    have he : L=timeLine v := (h t ht).mfderiv
    change L (1:ℝ)=v
    rw [he]
    change (1:ℝ) • v=v
    exact one_smul ℝ v
  · intro h t ht
    obtain ⟨hD,hv⟩ := h t ht
    apply hD.hasMFDerivAt.congr_mfderiv
    apply ContinuousLinearMap.ext
    intro u
    let r : ℝ := u
    let L : ℝ→L[ℝ]E := mfderiv IR IE γ t
    have hu : r • (1:ℝ)=r := by change r*1=r; exact mul_one r
    change L r = r • (show E from V t (γ t))
    calc
      _ = L (r • (1:ℝ)) := congrArg L hu.symm
      _ = r • L (1:ℝ) := L.map_smul r _
      _ = _ := by exact congrArg (fun y : E => r • y) hv
omit [IsManifold IE ∞ M] in
private theorem timePairLine (u : E) (v : ℝ) :
    (timeLine u).prod (timeLine v)=timeLine (u,v) := by
  apply ContinuousLinearMap.ext
  intro t
  rfl
theorem lifted_time_solution (V : ActualTimeField E M) (hV : SmoothTimeField V)
    (I : Set ℝ) (γ : ℝ→M) (hγ : ActualTimeSolutionOn V I γ) :
    IsMIntegralCurveOn (I:=IF) (fun t => (γ t,t))
      (timeSuspension V hV (fun _ => 1) contMDiff_const).atPoint I := by
  intro t ht
  have htD : HasMFDerivAt IR IR (id : ℝ→ℝ) t (timeLine (D:=ℝ) (1:ℝ)) := by
    apply (hasMFDerivAt_id (I:=IR) (x:=t)).congr_mfderiv
    apply ContinuousLinearMap.ext
    intro u
    change (show ℝ from u)=(show ℝ from u)*1
    rw [mul_one]
  let v : E := V t (γ t)
  have hℓ : HasMFDerivAt IR IE γ t (timeLine (D:=E) v) := hγ t ht
  have h := hℓ.prodMk htD
  have h' : HasMFDerivAt IR IF (fun u => (γ u,u)) t (timeLine (D:=E×ℝ) (v,1)) := by
    rw [modelWithCornersSelf_prod,←timePairLine v (1:ℝ)]
    exact h
  exact h'.hasMFDerivWithinAt
variable [T2Space M]
theorem native_time_solution_unique (V : ActualTimeField E M) (hV : SmoothTimeField V)
    {a b s : ℝ} (hs : s∈Ioo a b) (γ η : ℝ→M)
    (hγ : ActualTimeSolutionOn V (Ioo a b) γ) (hη : ActualTimeSolutionOn V (Ioo a b) η)
    (he : γ s=η s) : EqOn γ η (Ioo a b) := by
  let W := timeSuspension V hV (fun _ => 1) contMDiff_const
  have h := isMIntegralCurveOn_Ioo_eqOn_of_contMDiff_boundaryless hs
    (W.smooth.of_le (by simp)) (lifted_time_solution V hV _ γ hγ)
    (lifted_time_solution V hV _ η hη) (Prod.ext he rfl)
  intro t ht
  exact congrArg Prod.fst (h ht)
#print axioms native_time_solution_unique
end CannasHarness.Smooth.Ch06ActualTimeFlow
