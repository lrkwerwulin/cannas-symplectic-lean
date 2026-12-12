import CannasHarness.Chapter28ActualOriginalNativeCharacterIntegerMatrix

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 9000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Function Module BigOperators
open scoped ContDiff Manifold
namespace CannasHarness.RawActualOriginalNativeCharacterIntegerMatrix
open CannasHarness.Smooth
open CannasHarness.Chapter29StandardCircleProductManifold
open CannasHarness.Chapter28ActualMarkedStabilizerDiskFromLinearSlice
open CannasHarness.Chapter28NativeComplexModuleFromJ
open CannasHarness.Chapter28NativeHermitianCoreFromCompatible
open CannasHarness.Chapter28ActualOriginalNativeCharacterIntegerMatrix

variable {I J N E M:Type} [Fintype I] [DecidableEq I] [Fintype N]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M] [PreconnectedSpace M]
local notation "T" => (I→Circle)
local notation "G" => (N→Circle)
local notation "Dɢ" => CircleProductModel N
local notation "Iɢ" => 𝓘(ℝ,Dɢ)
local notation "Iₘ" => 𝓘(ℝ,E)
local instance stockAtlas : ChartedSpace Dɢ G := standardCircleProductChartedSpace N
local instance stockLie : LieGroup Iɢ ∞ G := standardCircleProductLieGroup N

/-- The literal original derivative on each native complex line,
along a true period-one marked circle, is the calibrated real
rotation of integral signed frequency. -/
theorem raw_original_marked_circle_native_rotation_integral
    (ψ:SmoothAction Dɢ G E M) (p:M) (C:Basis (I⊕J) ℤ (N→ℤ))
    (χ:ψ.stabilizer p≃*T) (hMark:∀c:T,(χ.symm c).val=actualMarkedActiveDiskMonomial C c)
    (Ω:SymplecticForm E M) (μ:M→Dɢ→L[ℝ]ℝ) (hψ:ψ.IsSymplectic Ω) (hμ:IsMomentMap ψ Ω μ)
    (hEff:∀g:G,(∀q:M,ψ.action g q=q)→g=1) :
    ∃(W:Submodule ℝ E)(P:NativeCompatibleHermitianData W),
      letI : Module ℂ W := nativeJComplexModule P.J P.square_neg
      ∃(K:Type)(b:Basis K ℂ W)(A:Matrix K I ℤ),
        (∀(k:K)(i:I)(t:ℝ),
          let h := χ.symm (Pi.mulSingle i (Circle.exp (2*Real.pi*t)))
          let z : ℂ := Circle.exp (2*Real.pi*(A k i:ℝ)*t)
          (mfderiv Iₘ Iₘ (ψ.action h.val) p:E→L[ℝ]E) (b k).val=
            z.re • (b k).val+z.im • (P.J (b k)).val) ∧
        Injective (fun (c:T)(k:K)↦∏ i:I,(c i)^(A k i)) := by
  obtain ⟨W,Q,P,K,b,φ,A,_hUW,_hD,_hB,_hFin,hQ,hφ,_hs,_hder,hA,_hIm,_hDim,hInj⟩ :=
    exists_actualOriginalNativeCharacterIntegerMatrix ψ p C χ hMark Ω μ hψ hμ hEff
  letI : Module ℂ W := nativeJComplexModule P.J P.square_neg
  refine ⟨W,P,K,b,A,?_,hInj⟩
  intro k i t
  let c : T := Pi.mulSingle i (Circle.exp (2*Real.pi*t))
  let h := χ.symm c
  let f : I→Circle := fun j↦(c j)^(A k j)
  have he := hA k h
  change φ k (χ.symm c)=∏ j:I,(χ (χ.symm c) j)^(A k j) at he
  rw [χ.apply_symm_apply] at he
  have hterm : (∏ j:I,f j)=f i := by
    apply Finset.prod_eq_single_of_mem i (Finset.mem_univ i)
    intro j _ hj
    simp [f,c,Pi.mulSingle_apply,hj]
  have hscale : (A k i:ℝ)*(2*Real.pi*t)=2*Real.pi*(A k i:ℝ)*t := by ring
  have hval : φ k h=Circle.exp (2*Real.pi*(A k i:ℝ)*t) := by
    change φ k h=∏ j:I,f j at he
    rw [he,hterm]
    simp only [f,c,Pi.mulSingle_eq_same]
    rw [←Circle.exp_intCast_mul,hscale]
  have hrot := hφ k h
  rw [hval,nativeJComplex_smul_formula] at hrot
  exact (hQ h (b k)).symm.trans (congrArg Subtype.val hrot)

#print axioms raw_original_marked_circle_native_rotation_integral
end CannasHarness.RawActualOriginalNativeCharacterIntegerMatrix
