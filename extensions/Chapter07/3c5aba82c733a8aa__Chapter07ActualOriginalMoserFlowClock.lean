import CannasHarness.Chapter07ActualOriginalMoserSuspension

/-! Actual scalar clock uniqueness for the genuine complete native
suspension. Equality of the clock does not depend on the initial
spatial point. On the original parameter interval it equals the
original time exactly, not a reparameterized value. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 20000000
noncomputable section
open Set Filter Topology Manifold Metric
open scoped ContDiff Manifold

namespace CannasHarness.Smooth.Ch07ActualOriginalMoserFlowClock
open Ch07ActualOriginalMoserSuspension Ch07ActualRelativeMoserField
open Ch30ActualCircleCoupling Ch27NativeCompactFlow
variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
local notation "IE" => 𝓘(ℝ,E)
local notation "IR" => 𝓘(ℝ,ℝ)
local notation "IP" => ModelWithCorners.prod IE IR
local notation "IF" => 𝓘(ℝ,E×ℝ)
local notation "N" => (M×ℝ)
local instance (priority:=10) clockProductChart : ChartedSpace (E×ℝ) N :=
  prodChartedSpace E M ℝ ℝ
local instance clockProductManifoldProd : IsManifold IP ∞ N := inferInstance
local instance clockProductManifold : IsManifold IF ∞ N := by
  have h : IsManifold IP ∞ N := clockProductManifoldProd
  rw [modelWithCornersSelf_prod]
  exact h

def actualScalarSuspensionField (b : ℝ→ℝ) (hb : ContDiff ℝ ∞ b) :
    SmoothVectorField ℝ ℝ := by
  let g : ℝ→ModelProd ℝ ℝ := fun t=>(t,b t)
  have hg : ContMDiff IR (IR).tangent ∞ g := by
    change ContMDiff IR (ModelWithCorners.prod IR IR) ∞ g
    rw [←modelWithCornersSelf_prod]
    exact (contDiff_id.prodMk hb).contMDiff
  have h : ContMDiff (IR).tangent (IR).tangent ∞
      ((tangentBundleModelSpaceHomeomorph IR).symm : ModelProd ℝ ℝ→TangentBundle IR ℝ) :=
    contMDiff_tangentBundleModelSpaceHomeomorph_symm
  exact ⟨b,h.comp hg⟩

theorem actual_native_suspension_projected_clock_ode
    (Y : SmoothVectorField (E×ℝ) N) (Φ : ActualNativeCompleteFlow Y)
    (b : ℝ→ℝ) (hb : ContDiff ℝ ∞ b)
    (hY : ∀ q : N, (show E×ℝ from Y.atPoint q).2=b q.2) (p : N) :
    IsMIntegralCurve (I:=IR) (fun t=>(Φ.eval (p,t)).2)
      (actualScalarSuspensionField b hb).atPoint := by
  intro t
  let q := Φ.eval (p,t)
  let L := ContinuousLinearMap.snd ℝ E ℝ
  have hS : HasMFDerivAt IF IR (Prod.snd : N→ℝ) q L := by
    rw [modelWithCornersSelf_prod]
    exact hasMFDerivAt_snd q
  have hD := hS.comp t (Φ.derivative p t)
  have he : L.comp ((1:ℝ→L[ℝ]ℝ).smulRight (Y.atPoint q)) =
      (1:ℝ→L[ℝ]ℝ).smulRight (b q.2) := by
    apply ContinuousLinearMap.ext
    intro u
    change u*(show E×ℝ from Y.atPoint q).2=u*b q.2
    rw [hY]
  change HasMFDerivAt IR IR (fun r=>(Φ.eval (p,r)).2) t
    (L.comp ((1:ℝ→L[ℝ]ℝ).smulRight (Y.atPoint q))) at hD
  rw [he] at hD
  exact hD

/-- True equal-clock fibres remain true equal-clock fibres at all
signed complete-flow times. No reference point or nonempty M needed. -/
theorem actual_native_suspension_shared_clock
    (Y : SmoothVectorField (E×ℝ) N) (Φ : ActualNativeCompleteFlow Y)
    (b : ℝ→ℝ) (hb : ContDiff ℝ ∞ b)
    (hY : ∀ q : N, (show E×ℝ from Y.atPoint q).2=b q.2)
    (p q : N) (hEq : p.2=q.2) (t : ℝ) :
    (Φ.eval (p,t)).2=(Φ.eval (q,t)).2 := by
  let lo := min 0 t-1
  let hi := max 0 t+1
  have h0 : (0:ℝ)∈Ioo lo hi := by
    have hl := min_le_left (0:ℝ) t
    have hh := le_max_left (0:ℝ) t
    exact ⟨by dsimp [lo]; linarith,by dsimp [hi]; linarith⟩
  have ht : t∈Ioo lo hi := by
    have hl := min_le_right (0:ℝ) t
    have hh := le_max_right (0:ℝ) t
    exact ⟨by dsimp [lo]; linarith,by dsimp [hi]; linarith⟩
  have hp := (actual_native_suspension_projected_clock_ode Y Φ b hb hY p).isMIntegralCurveOn (Ioo lo hi)
  have hq := (actual_native_suspension_projected_clock_ode Y Φ b hb hY q).isMIntegralCurveOn (Ioo lo hi)
  have hStart : (Φ.eval (p,0)).2=(Φ.eval (q,0)).2 := by rw [Φ.zero,Φ.zero,hEq]
  exact actual_native_flow_eq_on_interval (actualScalarSuspensionField b hb)
    (fun s=>(Φ.eval (p,s)).2) (fun s=>(Φ.eval (q,s)).2)
    lo hi 0 h0 hp hq hStart ht

/-- The true normalized clock on the exact original entire interval. -/
theorem actual_native_suspension_original_clock
    (Y : SmoothVectorField (E×ℝ) N) (Φ : ActualNativeCompleteFlow Y)
    {d : ℝ} (hd : 0<d)
    (hY : ∀ q : N, (show E×ℝ from Y.atPoint q).2=actualOriginalSuspensionClockBump hd q.2)
    (p : M) (t : ℝ) (ht : t∈timeInterval) :
    (Φ.eval ((p,0),t)).2=t := by
  let B := actualOriginalSuspensionClockBump hd
  let lo := -d/2
  let hi := 1+d/2
  have h0 : (0:ℝ)∈Ioo lo hi := ⟨by dsimp [lo]; linarith,by dsimp [hi]; linarith⟩
  have ht' : t∈Ioo lo hi := ⟨by dsimp [lo]; linarith [ht.1],by dsimp [hi]; linarith [ht.2]⟩
  have hI : IsMIntegralCurveOn (I:=IR) (fun s : ℝ=>s) (actualScalarSuspensionField B B.contDiff).atPoint (Ioo lo hi) := by
    intro s hs
    have hB : B s=1 := actual_original_suspension_bump_one hd ⟨hs.1.le,hs.2.le⟩
    have hi₀ : (1:ℝ→L[ℝ]ℝ).smulRight (1:ℝ)=ContinuousLinearMap.id ℝ ℝ := by
      apply ContinuousLinearMap.ext
      intro u
      change u*1=u
      exact mul_one u
    change HasMFDerivWithinAt IR IR (fun r : ℝ=>r) (Ioo lo hi) s
      ((1:ℝ→L[ℝ]ℝ).smulRight (B s))
    rw [hB,hi₀]
    exact (hasMFDerivAt_id (I:=IR) s).hasMFDerivWithinAt
  have hQ := (actual_native_suspension_projected_clock_ode Y Φ B B.contDiff hY (p,0)).isMIntegralCurveOn (Ioo lo hi)
  have hStart : (Φ.eval ((p,0),0)).2=(0:ℝ) := by rw [Φ.zero]
  exact actual_native_flow_eq_on_interval (actualScalarSuspensionField B B.contDiff)
    (fun s=>(Φ.eval ((p,0),s)).2) (fun s : ℝ=>s) lo hi 0 h0 hQ hI hStart ht'

#print axioms actual_native_suspension_projected_clock_ode
#print axioms actual_native_suspension_shared_clock
#print axioms actual_native_suspension_original_clock
end CannasHarness.Smooth.Ch07ActualOriginalMoserFlowClock

