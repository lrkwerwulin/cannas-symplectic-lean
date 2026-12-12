import CannasHarness.Chapter30ActualPrincipalCouplingChart
import CannasHarness.Chapter30PrincipalAngleBlockDeterminant

/-! Local Liouville coefficient in the actual (base, angle,
moment) chart. This is a coefficient equality, not a measure
pushforward or an orbifold reduction theorem. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 20000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Function Topology Manifold TopologicalSpace Matrix
open scoped ContDiff Manifold
namespace CannasHarness.Smooth.Ch30BookCircle
open Ch30ActualCircleCoupling

def principalAngleFrame {H ι : Type*} [Zero H] (b : ι→H) :
    ι⊕Fin 2→(H×ℝ)×ℝ :=
  Sum.elim (fun i => ((b i,0),0)) (fun j => if j=0 then ((0,1),0) else ((0,0),1))

variable {G F H Z B ι : Type*}
  [Group G] [TopologicalSpace G] [ChartedSpace ℝ G]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup H] [NormedSpace ℝ H]
  [TopologicalSpace Z] [ChartedSpace F Z] [IsManifold 𝓘(ℝ,F) ∞ Z]
  [TopologicalSpace B] [ChartedSpace H B]
local notation "IZ" => 𝓘(ℝ,F)
local notation "IB" => 𝓘(ℝ,H)
local notation "IR" => 𝓘(ℝ,ℝ)
local notation "IP" => ModelWithCorners.prod IB IR
variable {c : ℝ} {U : Opens B} {V : Opens Z}
local notation "X" => U×actualBookOpenTurn
local notation "J" => nativeMomentInterval c

/-- Matrix of the actual native pullback in the original
base-angle-moment order. The two mixed blocks are calculated,
not postulated or set to zero. -/
theorem actual_principal_coupling_chart_blocks [FiniteDimensional ℝ F]
    (φ : SmoothAction ℝ G F Z) (π : Z→B) (hπ : IsPrincipalBundle (F:=H) φ π)
    (j : ActualBookCircleMarking G) (s : U→Z) (d : Diffeomorph IP IZ X V ∞)
    (hA : ∀ q : X, (d q:Z)=φ.action (j.exp (q.2:ℝ)) (s q.1))
    (hP : ∀ q : X, π (d q:Z)=(q.1:B))
    (omega β : Form H B 2) (α : Form F Z 1) (hα : α.IsSmooth)
    (hβ : (Form.pullback π β : Form F Z 2)=Form.exteriorDerivative α)
    (hNorm : ∀ z, Form.eval₁ α z (φ.fundamental (1:ℝ) z)=1)
    (p : X×J) (b : ι→H) :
    let f : X×J→Z×J := fun q => (d q.1,q.2)
    let L : (H×ℝ)→L[ℝ] F := mfderiv IP IZ (fun q => (d q:Z)) p.1
    let sigma : Form ((H×ℝ)×ℝ) (X×J) 2 :=
      Form.pullback f (actualNativeCouplingForm (Form.pullback π omega) α)
    let A : Matrix ι ι ℝ := fun i j' =>
      Form.eval₂ (omega-(p.2:ℝ) • β) (p.1.1:B) (b i) (b j')
    let a : ι→ℝ := fun i => Form.eval₁ α (d p.1:Z) (L (b i,0))
    (fun i j' => Form.eval₂ sigma p (principalAngleFrame b i) (principalAngleFrame b j')) =
      principalAngleBlockMatrix A a j.scale := by
  let f : X×J→Z×J := fun q => (d q.1,q.2)
  let L : (H×ℝ)→L[ℝ] F := mfderiv IP IZ (fun q => (d q:Z)) p.1
  let sigma : Form ((H×ℝ)×ℝ) (X×J) 2 :=
    Form.pullback f (actualNativeCouplingForm (Form.pullback π omega) α)
  let A : Matrix ι ι ℝ := fun i j' =>
    Form.eval₂ (omega-(p.2:ℝ) • β) (p.1.1:B) (b i) (b j')
  let a : ι→ℝ := fun i => Form.eval₁ α (d p.1:Z) (L (b i,0))
  let z : Z := d p.1
  let gamma := omega-(p.2:ℝ) • β
  let cov : F→L[ℝ] ℝ := nativeOneCovector (show F [⋀^Fin 1]→L[ℝ] ℝ from α z)
  have he (u v : (H×ℝ)×ℝ) :
      Form.eval₂ sigma p u v=Form.eval₂ gamma (p.1.1:B) u.1.1 v.1.1+
        Form.eval₁ α z (L u.1)*v.2-u.2*Form.eval₁ α z (L v.1) :=
    actual_principal_open_turn_coupling_eval φ π hπ j s d hA hP omega β α hα hβ p u v
  have hCov (v : F) : cov v=Form.eval₁ α z v := nativeOneCovector_eval _ v
  have h1 : Form.eval₁ α z (L (0,1))=j.scale := by
    have hJ : L (0,1)=j.scale • (show F from φ.fundamental (1:ℝ) z) :=
      (actual_principal_open_turn_native_jet φ π hπ j s d hA hP p.1).2
    have hx : cov (φ.fundamental (1:ℝ) z)=1 :=
      (nativeOneCovector_eval _ _).trans (hNorm z)
    calc
      _ = cov (L (0,1)) := (hCov _).symm
      _ = _ := by rw [hJ,map_smul,hx,smul_eq_mul,mul_one]
  have h0 : Form.eval₁ α z (L (0,0))=0 := by
    calc
      _ = cov (L (0,0)) := (hCov _).symm
      _ = _ := by
        change cov (L 0)=0
        rw [map_zero,map_zero]
  have h₀b (v : H) : Form.eval₂ gamma (p.1.1:B) 0 v=0 :=
    (gamma (p.1.1:B)).map_coord_zero (0 : Fin 2) rfl
  have hb₀ (u : H) : Form.eval₂ gamma (p.1.1:B) u 0=0 :=
    (gamma (p.1.1:B)).map_coord_zero (1 : Fin 2) rfl
  change (fun i j' => Form.eval₂ sigma p (principalAngleFrame b i) (principalAngleFrame b j')) =
    principalAngleBlockMatrix A a j.scale
  funext i j'
  rw [he]
  rcases i with i|i <;> rcases j' with j'|j'
  · simp [principalAngleFrame,principalAngleBlockMatrix,A,gamma]
  · fin_cases j' <;>
      simp [principalAngleFrame,principalAngleBlockMatrix,principalAngleMixedColumns,a,z,gamma,hb₀]
  · fin_cases i <;>
      simp [principalAngleFrame,principalAngleBlockMatrix,principalAngleMixedRows,
        principalAngleMixedColumns,a,z,gamma,h₀b]
  · fin_cases i <;> fin_cases j' <;>
      simp [principalAngleFrame,principalAngleBlockMatrix,principalAngleVerticalBlock,
        h0,h1,hb₀]

/-- The genuine local nonnegative symplectic coefficient (in any
fixed base frame) is the base affine coefficient times the
absolute value of the measured period-one angular scale. -/
theorem actual_principal_coupling_chart_sqrt_det [FiniteDimensional ℝ F] [IsManifold IR ∞ G]
    [Fintype ι] [DecidableEq ι]
    (φ : SmoothAction ℝ G F Z) (π : Z→B) (hπ : IsPrincipalBundle (F:=H) φ π)
    (j : ActualBookCircleMarking G) (s : U→Z) (d : Diffeomorph IP IZ X V ∞)
    (hA : ∀ q : X, (d q:Z)=φ.action (j.exp (q.2:ℝ)) (s q.1))
    (hP : ∀ q : X, π (d q:Z)=(q.1:B))
    (omega β : Form H B 2) (α : Form F Z 1) (hα : α.IsSmooth)
    (hβ : (Form.pullback π β : Form F Z 2)=Form.exteriorDerivative α)
    (hNorm : ∀ z, Form.eval₁ α z (φ.fundamental (1:ℝ) z)=1)
    (p : X×J) (b : ι→H) :
    let f : X×J→Z×J := fun q => (d q.1,q.2)
    let sigma : Form ((H×ℝ)×ℝ) (X×J) 2 :=
      Form.pullback f (actualNativeCouplingForm (Form.pullback π omega) α)
    let A : Matrix ι ι ℝ := fun i j' =>
      Form.eval₂ (omega-(p.2:ℝ) • β) (p.1.1:B) (b i) (b j')
    let K : Matrix (ι⊕Fin 2) (ι⊕Fin 2) ℝ := fun i j' =>
      Form.eval₂ sigma p (principalAngleFrame b i) (principalAngleFrame b j')
    Real.sqrt K.det = |j.scale| * Real.sqrt A.det := by
  dsimp only
  rw [actual_principal_coupling_chart_blocks φ π hπ j s d hA hP omega β α hα hβ hNorm p b]
  exact principal_angle_block_density _ _ _ j.scale_ne_zero

#print axioms actual_principal_coupling_chart_blocks
#print axioms actual_principal_coupling_chart_sqrt_det
end CannasHarness.Smooth.Ch30BookCircle
