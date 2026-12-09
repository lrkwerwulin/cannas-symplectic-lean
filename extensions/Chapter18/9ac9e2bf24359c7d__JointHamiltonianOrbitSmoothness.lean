import CannasHarness.CannasSix.Ch18.JointHamiltonianOrbitLocalInverse
import CannasHarness.CannasSix.Ch18.LieFieldGeometry
import Mathlib.Analysis.Normed.Operator.Bilinear

/-! Smoothness of the book's actual ambient orbit maps follows from
C¹ of the actual joint orbit at its origin. After charting the
manifold, the full derivative is the smooth finite family of
Hamiltonian fields at the endpoint. Ordinary differentiation
bootstrapping gives C-infinity, not an additional smooth-dependence
axiom. Commutation of the genuine time maps and the initial C¹
regularity remain separate analytical tasks. -/

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1900000

noncomputable section
open Set Function Filter
open scoped ContDiff Manifold Topology BigOperators

namespace CannasHarness.Smooth.Ch18RegularCoordinateFlow

private theorem smooth_of_derivative_readout
    {V E : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (U : Set V) (W : Set E) (hU : IsOpen U)
    (φ : V → E) (G : E → V →L[ℝ] E)
    (hmap : MapsTo φ U W) (hd : DifferentiableOn ℝ φ U)
    (hG : ContDiffOn ℝ ∞ G W)
    (hread : ∀ v ∈ U, fderiv ℝ φ v = G (φ v)) :
    ContDiffOn ℝ ∞ φ U := by
  apply contDiffOn_infty.mpr
  intro m
  induction m with
  | zero => exact contDiffOn_zero.mpr hd.continuousOn
  | succ m ih =>
      rw [Nat.cast_succ,contDiffOn_succ_iff_fderiv_of_isOpen hU]
      refine ⟨hd,by simp,?_⟩
      exact ((hG.of_le (show (m : ℕ∞ω) ≤ ∞ from WithTop.coe_le_coe.mpr le_top)).comp ih hmap).congr
        (fun v hv => hread v hv)

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M] {n : ℕ}

local notation "IE" => 𝓘(ℝ,E)
local notation "Vn" => IntegralCoordinates n
local notation "IV" => 𝓘(ℝ,Vn)

theorem ambientJointOrbit_recenter
    (sys : HamiltonianSystem E M) (f : Fin n → M → ℝ) (c : Vn)
    (hc : CompleteCoordinateFamily sys f c) (hi : IsIntegrableFamily sys f)
    (hcomm : ActualCoordinateFlowsCommute sys f c hc hi)
    (p : integralLevel f c) (v : Vn) :
    ambientJointOrbit sys f c hc hi hcomm (actualJointLevelOrbit sys f c hc hi hcomm p v) ∘
      (fun w : Vn => w - v) = ambientJointOrbit sys f c hc hi hcomm p := by
  funext w
  let a := jointCoordinateAction sys f c hc hi hcomm
  change (a.vadd (w-v) (a.vadd v p)).val = (a.vadd w p).val
  exact congrArg Subtype.val ((a.add_vadd (w-v) v p).symm.trans
    (congrArg (fun z : Vn => a.vadd z p) (sub_add_cancel w v)))

theorem ambientJointOrbit_contMDiff_one_of_C1AtZero
    (sys : HamiltonianSystem E M) (f : Fin n → M → ℝ) (c : Vn)
    (hc : CompleteCoordinateFamily sys f c) (hi : IsIntegrableFamily sys f)
    (hcomm : ActualCoordinateFlowsCommute sys f c hc hi)
    [ChartedSpace Vn (integralLevel f c)] [IsManifold IV ∞ (integralLevel f c)]
    (hs : ContMDiff IV IE ∞ (Subtype.val : integralLevel f c → M))
    (hC : ActualJointOrbitC1AtZero sys f c hc hi hcomm)
    (p : integralLevel f c) :
    ContMDiff IV IE 1 (ambientJointOrbit sys f c hc hi hcomm p) := by
  intro v
  let A := ambientJointOrbit sys f c hc hi hcomm
  let Q := actualJointLevelOrbit sys f c hc hi hcomm
  let B := A (Q p v)
  let T : Vn → Vn := fun w => w - v
  have hs₁ : ContMDiff IV IE 1 (Subtype.val : integralLevel f c → M) := hs.of_le (by simp)
  have hB : ContMDiffAt IV IE 1 B 0 := hs₁.contMDiffAt.comp 0 (hC (Q p v))
  have hT : ContMDiffAt IV IV 1 T v :=
    ((contDiff_id.sub contDiff_const).contDiffAt : ContDiffAt ℝ 1 T v).contMDiffAt
  have ht : T v = 0 := sub_self _
  have hb : ContMDiffAt IV IE 1 B (T v) := ht.symm ▸ hB
  have h := hb.comp v hT
  rw [ambientJointOrbit_recenter sys f c hc hi hcomm p v] at h
  exact h

/-- At every genuine flow time the actual derivative applied to one
unit coordinate is the corresponding original Hamiltonian field
at the actual endpoint. -/
theorem ambientJointOrbit_mfderiv_axis_at
    (sys : HamiltonianSystem E M) (f : Fin n → M → ℝ) (c : Vn)
    (hc : CompleteCoordinateFamily sys f c) (hi : IsIntegrableFamily sys f)
    (hcomm : ActualCoordinateFlowsCommute sys f c hc hi)
    [ChartedSpace Vn (integralLevel f c)] [IsManifold IV ∞ (integralLevel f c)]
    (hs : ContMDiff IV IE ∞ (Subtype.val : integralLevel f c → M))
    (hC : ActualJointOrbitC1AtZero sys f c hc hi hcomm)
    (p : integralLevel f c) (v : Vn) (i : Fin n) :
    mfderiv IV IE (ambientJointOrbit sys f c hc hi hcomm p) v (EuclideanSpace.single i 1) =
      hamiltonianVector sys.symplectic (f i) (ambientJointOrbit sys f c hc hi hcomm p v) := by
  let A := ambientJointOrbit sys f c hc hi hcomm
  let Q := actualJointLevelOrbit sys f c hc hi hcomm
  let B := A (Q p v)
  let T : Vn → Vn := fun w => w - v
  have ht : T v = 0 := sub_self _
  have hB : MDifferentiableAt IV IE B 0 := by
    have hReg := ambientJointOrbit_contMDiff_one_of_C1AtZero sys f c hc hi hcomm hs hC (Q p v)
    exact hReg.mdifferentiableAt (by simp)
  have hT : HasFDerivAt T (ContinuousLinearMap.id ℝ Vn) v := (hasFDerivAt_id v).sub_const v
  have hb : MDifferentiableAt IV IE B (T v) := ht.symm ▸ hB
  have hD := mfderiv_comp v hb hT.differentiableAt.mdifferentiableAt
  rw [ambientJointOrbit_recenter sys f c hc hi hcomm p v, mfderiv_eq_fderiv, hT.fderiv] at hD
  have hE : (show Vn →L[ℝ] E from mfderiv IV IE B (T v)) =
      (show Vn →L[ℝ] E from mfderiv IV IE B 0) :=
    congrArg (fun x : Vn => (show Vn →L[ℝ] E from mfderiv IV IE B x)) ht
  change (show Vn →L[ℝ] E from mfderiv IV IE (A p) v) =
    (show Vn →L[ℝ] E from mfderiv IV IE B (T v)).comp (ContinuousLinearMap.id ℝ Vn) at hD
  rw [hE,ContinuousLinearMap.comp_id] at hD
  exact (congrArg (fun l : Vn →L[ℝ] E => l (EuclideanSpace.single i 1)) hD).trans
    (ambientJointOrbit_mfderiv_axis sys f c hc hi hcomm (Q p v) hB i)

/-- The smooth ambient joint orbit required by the canonical
book conclusion follows from the genuine C¹ input and smooth
Hamiltonian fields. No separate infinite-order flow input. -/
theorem ambientJointOrbit_contMDiff_top_of_C1AtZero
    (sys : HamiltonianSystem E M) (f : Fin n → M → ℝ) (c : Vn)
    (hc : CompleteCoordinateFamily sys f c) (hi : IsIntegrableFamily sys f)
    (hcomm : ActualCoordinateFlowsCommute sys f c hc hi)
    [ChartedSpace Vn (integralLevel f c)] [IsManifold IV ∞ (integralLevel f c)]
    (hs : ContMDiff IV IE ∞ (Subtype.val : integralLevel f c → M))
    (hC : ActualJointOrbitC1AtZero sys f c hc hi hcomm)
    (p : integralLevel f c) :
    ContMDiff IV IE ∞ (ambientJointOrbit sys f c hc hi hcomm p) := by
  intro v
  let A := ambientJointOrbit sys f c hc hi hcomm
  let x := A p v
  let e := chartAt E x
  let U := (A p) ⁻¹' e.source
  let g : Vn → E := e ∘ A p
  have hA := ambientJointOrbit_contMDiff_one_of_C1AtZero sys f c hc hi hcomm hs hC p
  have hU : IsOpen U := e.open_source.preimage hA.continuous
  have hv : v ∈ U := mem_chart_source E x
  have hg : ContDiffOn ℝ 1 g U := by
    apply contMDiffOn_iff_contDiffOn.mp
    have he : ContMDiffOn IE IE 1 e e.source := contMDiffOn_chart
    exact he.comp hA.contMDiffOn (fun _ hr => hr)
  let X (i : Fin n) : SmoothVectorField E M :=
    ⟨hamiltonianVector sys.symplectic (f i),
      Ch18IntegralMotion.canonicalHamiltonian_smooth sys.symplectic (f i) (hi.2.2.1 i)⟩
  let Y (i : Fin n) (y : E) : E :=
    let q := e.symm y
    mfderiv IE IE e q ((X i).atPoint q)
  have hY (i : Fin n) : ContDiffOn ℝ ∞ (Y i) e.target :=
    Ch18LieInclusions.smoothVectorField_coordInChart (X i) x
  let B (i : Fin n) : E →L[ℝ] (Vn →L[ℝ] E) :=
    ContinuousLinearMap.smulRightL ℝ Vn E (EuclideanSpace.proj i)
  let G (y : E) : Vn →L[ℝ] E := ∑ i, B i (Y i y)
  have hG : ContDiffOn ℝ ∞ G e.target :=
    ContDiffOn.sum (fun i _ => (B i).contDiff.comp_contDiffOn (hY i))
  have hGread (y : E) (i : Fin n) : G y (EuclideanSpace.single i 1) = Y i y := by
    classical
    simp [G,B,ContinuousLinearMap.smulRightL_apply_apply,PiLp.single_apply,EuclideanSpace.single]
  have hRead (u : Vn) (hu : u ∈ U) : fderiv ℝ g u = G (g u) := by
    have he : MDifferentiableAt IE IE e (A p u) :=
      (mdifferentiable_chart (I := IE) x).mdifferentiableAt hu
    have hd := mfderiv_comp u he (hA.mdifferentiableAt (by simp))
    rw [mfderiv_eq_fderiv] at hd
    let b := (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
    apply ContinuousLinearMap.coe_injective
    refine b.ext (fun i => ?_)
    change fderiv ℝ g u (EuclideanSpace.basisFun (Fin n) ℝ i) =
      G (g u) (EuclideanSpace.basisFun (Fin n) ℝ i)
    rw [EuclideanSpace.basisFun_apply,hGread]
    have h := congrArg (fun l : Vn →L[ℝ] E => l (EuclideanSpace.single i 1)) hd
    calc
      _ = mfderiv IE IE e (A p u) (mfderiv IV IE (A p) u (EuclideanSpace.single i 1)) := h
      _ = mfderiv IE IE e (A p u) ((X i).atPoint (A p u)) :=
        congrArg (fun z : E => (show E from mfderiv IE IE e (A p u) z))
          (ambientJointOrbit_mfderiv_axis_at sys f c hc hi hcomm hs hC p u i)
      _ = _ := by
        have hu' : e.symm (g u) = A p u := e.left_inv hu
        exact congrArg (fun q : M => (show E from mfderiv IE IE e q ((X i).atPoint q))) hu'.symm
  have hmaps : MapsTo g U e.target := fun u hu => e.map_source hu
  have hsmooth := smooth_of_derivative_readout U e.target hU g G hmaps
    (hg.differentiableOn (by simp)) hG hRead
  have hgAt : ContMDiffAt IV IE ∞ g v :=
    (hsmooth.contDiffAt (hU.mem_nhds hv)).contMDiffAt
  have hsAt : ContMDiffAt IE IE ∞ e.symm (g v) :=
    contMDiffAt_symm_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas (I := IE) x)
      (e.map_source hv)
  apply (hsAt.comp v hgAt).congr_of_eventuallyEq
  filter_upwards [hU.mem_nhds hv] with u hu
  exact (e.left_inv hu).symm

end CannasHarness.Smooth.Ch18RegularCoordinateFlow
