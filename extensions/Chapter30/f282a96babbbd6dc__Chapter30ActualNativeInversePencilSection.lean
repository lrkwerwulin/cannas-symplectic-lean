import CannasHarness.Chapter30ActualNativeInversePencil
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv

/-! The signed inverse pencil field is genuinely jointly smooth into
the native tangent bundle on the actual open nondegenerate locus.
Its chart equation and transformations are derived by the true
inverse chart jets, not supplied by a native field assumption. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 35000000
set_option backward.isDefEq.respectTransparency false

noncomputable section
open Set Filter Function Topology Manifold Module Bundle
open scoped ContDiff Manifold
namespace CannasHarness.Smooth.Ch30ActualCircleCoupling

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
local notation "IR" => 𝓘(ℝ,ℝ)
local notation "IE" => 𝓘(ℝ,E)
local notation "IT" => ModelWithCorners.prod IR IE
local notation "Alt1" => (E [⋀^Fin 1]→L[ℝ] ℝ)
local notation "Alt2" => (E [⋀^Fin 2]→L[ℝ] ℝ)

theorem actual_native_chart_tangent_coordinate (p q : M) (u : E)
    (hq : q∈(chartAt E p).source) :
    (trivializationAt E (TangentSpace IE) p (⟨q,u⟩ : TangentBundle IE M)).2=
      (show E→L[ℝ] E from mfderiv IE IE (chartAt E p) q) u := by
  have h := (mdifferentiable_chart (I:=IE) p).mdifferentiableAt hq
  rw [TangentBundle.trivializationAt_apply,mfderiv,if_pos h]
  rfl

omit [IsManifold 𝓘(ℝ,E) ∞ M] in
private theorem native_moser_chart_pullback_eval {k : ℕ} (A : Form E M k)
    (p : M) (y : E) (v : Fin k → E) :
    A.inChart p y v=A ((chartAt E p).symm y)
      (fun j => (show E→L[ℝ] E from mfderiv IE IE (chartAt E p).symm y) (v j)) := rfl

private theorem chart_nondegenerate_of_original (A : Form E M 2) (p : M) (y : E)
    (hy : y∈(chartAt E p).target)
    (hA : actualNativeLeftNondegenerate (show Alt2 from A ((chartAt E p).symm y))) :
    actualNativeLeftNondegenerate (A.inChart p y) := by
  let L := (mdifferentiable_chart (I:=IE) p).symm.mfderiv hy
  intro u hu
  apply L.injective
  rw [map_zero]
  apply hA
  intro v
  obtain ⟨w,rfl⟩ := L.surjective v
  have hh := hu w
  rw [native_moser_chart_pullback_eval] at hh
  change A ((chartAt E p).symm y) (fun j => L (![u,w] j))=0 at hh
  have hL : (fun j : Fin 2 => L (![u,w] j))=![L u,L w] := by
    funext j
    fin_cases j <;> rfl
  rw [hL] at hh
  exact hh

variable [FiniteDimensional ℝ E]

/-- The literal Euclidean coefficient field seen in a true chart. -/
def actualNativeSignedPencilChartField (A B : Form E M 2) (P : Form E M 1)
    (p : M) (q : ℝ×E) : E :=
  ((actualNativeCouplingAffine A B q.1).inChart p q.2).curryLeft.inverse (-P.inChart p q.2)

theorem actual_native_signed_pencil_chart_coordinate (A B : Form E M 2) (P : Form E M 1)
    (s : ℝ) (p q : M) (hq : q∈(chartAt E p).source)
    (hnd : actualNativeLeftNondegenerate (show Alt2 from actualNativeCouplingAffine A B s q)) :
    (show E→L[ℝ] E from mfderiv IE IE (chartAt E p) q) (actualNativeSignedPencilField A B P s q)=
      actualNativeSignedPencilChartField A B P p (s,chartAt E p q) := by
  let c := chartAt E p
  let y := c q
  let C : E→L[ℝ] E := mfderiv IE IE c q
  let D : E→L[ℝ] E := mfderiv IE IE c.symm y
  let Q := actualNativeCouplingAffine A B s
  let X : E := actualNativeSignedPencilField A B P s q
  have hy : y∈c.target := c.map_source hq
  have he : c.symm y=q := c.left_inv hq
  have hDX : D (C X)=X :=
    congrArg (fun L : E→L[ℝ] E => L X) ((mdifferentiable_chart (I:=IE) p).symm_comp_deriv hq)
  have hnd' : actualNativeLeftNondegenerate (show Alt2 from Q (c.symm y)) := by
    rw [he]; exact hnd
  have hi := actual_native_curryLeft_invertible (Q.inChart p y)
    (chart_nondegenerate_of_original Q p y hy hnd')
  change C X=(Q.inChart p y).curryLeft.inverse (-P.inChart p y)
  symm
  apply hi.inverse_apply_eq.mpr
  apply ContinuousAlternatingMap.ext
  intro v
  have hv : v=![v 0] := by funext j; fin_cases j; rfl
  rw [hv,ContinuousAlternatingMap.curryLeft_apply_apply,native_moser_chart_pullback_eval]
  have h₂ : (fun j : Fin 2 => D ((Matrix.vecCons (C X) ![v 0]) j))=![X,D (v 0)] := by
    funext j
    fin_cases j
    · exact hDX
    · rfl
  have h₁ : (fun j : Fin 1 => D (![v 0] j))=![D (v 0)] := by
    funext j
    fin_cases j
    rfl
  symm
  change Q (c.symm y) (fun j => D ((Matrix.vecCons (C X) ![v 0]) j))=-(P.inChart p y ![v 0])
  rw [native_moser_chart_pullback_eval,h₂,h₁,he]
  exact actual_native_signed_pencil_contraction A B P s q hnd (D (v 0))

variable [CompleteSpace E]

theorem actual_native_signed_pencil_chart_smoothAt (A B : Form E M 2)
    (hA : A.IsSmooth) (hB : B.IsSmooth) (P : Form E M 1) (hP : P.IsSmooth)
    (p : M) (s : ℝ) (y : E) (hy : y∈(chartAt E p).target)
    (hnd : actualNativeLeftNondegenerate
      (show Alt2 from actualNativeCouplingAffine A B s ((chartAt E p).symm y))) :
    ContDiffAt ℝ ∞ (actualNativeSignedPencilChartField A B P p) (s,y) := by
  let c := chartAt E p
  let L := ContinuousAlternatingMap.curryLeftLI (𝕜:=ℝ) (E:=E) (F:=ℝ) (n:=1)
  let Q : ℝ×E→Alt2 := fun z => (actualNativeCouplingAffine A B z.1).inChart p z.2
  let C : ℝ×E→(E→L[ℝ] Alt1) := fun z => (Q z).curryLeft
  have hc : c.target∈𝓝 y := c.open_target.mem_nhds hy
  have hA₁ := ((hA p).contDiffAt hc).comp (s,y)
    (contDiffAt_snd : ContDiffAt ℝ ∞ (Prod.snd : ℝ×E→E) (s,y))
  have hB₁ := ((hB p).contDiffAt hc).comp (s,y)
    (contDiffAt_snd : ContDiffAt ℝ ∞ (Prod.snd : ℝ×E→E) (s,y))
  have hQeq : Q=(fun z : ℝ×E => (1-z.1) • A.inChart p z.2+z.1 • B.inChart p z.2) := by
    funext z
    apply ContinuousAlternatingMap.ext
    intro v
    rfl
  have hQ : ContDiffAt ℝ ∞ Q (s,y) := by
    rw [hQeq]
    exact ((contDiffAt_const.sub contDiffAt_fst).smul hA₁).add (contDiffAt_fst.smul hB₁)
  have hL : ContDiff ℝ ∞ L :=
    LinearIsometry.contDiff (𝕜:=ℝ) (n:=∞)
      (E:=E [⋀^Fin (1+1)]→L[ℝ] ℝ) (F:=E→L[ℝ] Alt1) (by exact L)
  have hC : ContDiffAt ℝ ∞ C (s,y) := hL.contDiffAt.comp (s,y) hQ
  have hi : (C (s,y)).IsInvertible := actual_native_curryLeft_invertible (Q (s,y))
    (chart_nondegenerate_of_original (actualNativeCouplingAffine A B s) p y hy hnd)
  have hI : ContDiffAt ℝ ∞ (fun z : ℝ×E => (C z).inverse) (s,y) :=
    hi.contDiffAt_map_inverse.comp (s,y) hC
  have hR : ContDiffAt ℝ ∞ (fun z : ℝ×E => -P.inChart p z.2) (s,y) :=
    (((hP p).contDiffAt hc).comp (s,y)
      (contDiffAt_snd : ContDiffAt ℝ ∞ (Prod.snd : ℝ×E→E) (s,y))).neg
  exact hI.clm_apply hR

/-- Genuine native joint smoothness on the full actual open
nondegenerate comparison locus. -/
theorem actual_native_signed_pencil_field_smoothOn (A B : Form E M 2)
    (hA : A.IsSmooth) (hB : B.IsSmooth) (P : Form E M 1) (hP : P.IsSmooth) :
    ContMDiffOn IT (IE).tangent ∞ (fun q : ℝ×M =>
      (⟨q.2,actualNativeSignedPencilField A B P q.1 q.2⟩ : TangentBundle IE M))
      {q : ℝ×M | actualNativeLeftNondegenerate (show Alt2 from actualNativeCouplingAffine A B q.1 q.2)} := by
  let D := {q : ℝ×M | actualNativeLeftNondegenerate (show Alt2 from actualNativeCouplingAffine A B q.1 q.2)}
  have hD : IsOpen D := actual_native_affine_pencil_nondegenerate_isOpen A B hA hB
  intro q hq
  apply ContMDiffAt.contMDiffWithinAt
  let p := q.2
  let c := chartAt E p
  have hx : q.2∈c.source := mem_chart_source E p
  have hy : c q.2∈c.target := c.map_source hx
  have hn : actualNativeLeftNondegenerate
      (show Alt2 from actualNativeCouplingAffine A B q.1 (c.symm (c q.2))) := by
    rw [c.left_inv hx]; exact hq
  let g := actualNativeSignedPencilChartField A B P p
  have hg := actual_native_signed_pencil_chart_smoothAt A B hA hB P hP p q.1 (c q.2) hy hn
  have he : ContMDiffAt IE IE ∞ c q.2 :=
    (contMDiffOn_chart (I:=IE) (x:=p) q.2 hx).contMDiffAt (c.open_source.mem_nhds hx)
  have hCL : ContMDiffAt IT 𝓘(ℝ,ℝ×E) ∞ (fun z : ℝ×M => (z.1,c z.2)) q :=
    contMDiffAt_fst.prodMk_space (he.comp q contMDiffAt_snd)
  have hS : ContMDiffAt IT IE ∞ (fun z : ℝ×M => g (z.1,c z.2)) q :=
    hg.contMDiffAt.comp q hCL
  apply Bundle.contMDiffAt_totalSpace.mpr
  refine ⟨contMDiffAt_snd,hS.congr_of_eventuallyEq ?_⟩
  have hChart : ∀ᶠ z : ℝ×M in 𝓝 q,z.2∈c.source :=
    (c.open_source.preimage continuous_snd).mem_nhds hx
  filter_upwards [hChart,hD.mem_nhds hq] with z hz hzD
  rw [actual_native_chart_tangent_coordinate p z.2 _ hz]
  exact actual_native_signed_pencil_chart_coordinate A B P z.1 p z.2 hz hzD

#print axioms actual_native_chart_tangent_coordinate
#print axioms actual_native_signed_pencil_chart_coordinate
#print axioms actual_native_signed_pencil_chart_smoothAt
#print axioms actual_native_signed_pencil_field_smoothOn
end CannasHarness.Smooth.Ch30ActualCircleCoupling
