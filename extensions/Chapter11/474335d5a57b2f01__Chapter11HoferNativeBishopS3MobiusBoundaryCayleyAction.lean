import CannasHarness.Chapter11HoferNativeBishopS3MarkedUndoGeometricImages
import CannasHarness.Chapter11HoferNativeBishopCommonAngleDensity

/-! The true positively oriented source Cayley parameter turns the real
unit-disk automorphism into a positive dilation. This compares the
actual tangent contact densities of the same two standard-sphere rows. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 19000000
set_option synthInstance.maxHeartbeats 1400000
noncomputable section
open Set Function Complex Manifold
open scoped ContDiff Manifold
namespace CannasHarness.Smooth.Ch11HoferNativeBubble
open Ch11ActualStandardS3Radial Ch11HoferNativeStandardS3 Ch11HoferEnergy Ch11HoferNativeDisk
open Ch11HoferNativeBoundary
local notation "P" => CylinderModel
local notation "CE" => Complex.equivRealProdCLM
local notation "B" => nativeBishopUnitMobius
local notation "F" => nativeBishopStandardS3ConcreteShrinkingMobiusFamily
local notation "G" => nativeBishopS3ActualZeroParameterRadialRows
local notation "e" => nativeBishopS3ShrinkingMobiusRadius
local notation "pn" => nativeBishopS3EscapingMobiusParameter
local notation "α" => actualWeinsteinStandardAlphaS3
local notation "arc" => nativeHoferOriginalCayleySeamArc 1 2 (1:ℂ)
local notation "IS" => 𝓘(ℝ,E₃)
local notation "IR" => 𝓘(ℝ,ℝ)
local notation "IP" => 𝓘(ℝ,P)

def nativeBishopRealMobiusPositiveCayleyScale (p : ℝ) : ℝ := (1+p)/(1-p)

theorem native_bishop_unit_mobius_positive_cayley_scale {p : ℝ} (hp : |p|<1) :
    0<nativeBishopRealMobiusPositiveCayleyScale p := by
  obtain ⟨h₀,h₁⟩ := abs_lt.mp hp
  unfold nativeBishopRealMobiusPositiveCayleyScale
  exact div_pos (by linarith only [h₀]) (sub_pos.mpr h₁)

theorem native_bishop_unit_mobius_exact_real_axis_cayley {p : ℝ} (hp : |p|<1) (t : ℝ) :
    B p (nativeUnitCayley 1 ((t:ℂ)*I))=
      nativeUnitCayley 1 (((nativeBishopRealMobiusPositiveCayleyScale p*t:ℝ):ℂ)*I) := by
  let k := nativeBishopRealMobiusPositiveCayleyScale p
  let q := (p:ℂ)
  let a := (1:ℂ)-q
  let b := (1:ℂ)+q
  let i := (t:ℂ)*I
  let D := (1:ℂ)-i
  have hr : (1:ℝ)-p≠0 := (sub_pos.mpr (abs_lt.mp hp).2).ne'
  have ha : a≠0 := by
    have h := Complex.ofReal_ne_zero.mpr hr
    push_cast at h
    exact h
  have hk : a*(k:ℂ)=b := by
    change (1-(p:ℂ))*(((1+p)/(1-p):ℝ):ℂ)=1+(p:ℂ)
    push_cast
    exact mul_div_cancel₀ _ ha
  have hD : D≠0 := by
    have hh : (nativeCayleyDenom 1 i).re=1 := by
      dsimp [nativeCayleyDenom,i]
      simp [Complex.mul_re]
    intro h
    have h' : nativeCayleyDenom 1 i=0 := by simpa only [nativeCayleyDenom,Complex.ofReal_one,one_mul] using h
    rw [h',Complex.zero_re] at hh
    exact zero_ne_one hh
  have hN : (1+i)/D-q=(a+b*i)/D := by
    apply (eq_div_iff hD).mpr
    rw [sub_mul,div_mul_cancel₀ _ hD]
    dsimp [D,a,b]
    ring
  have hT : 1-q*((1+i)/D)=(a-b*i)/D := by
    apply (eq_div_iff hD).mpr
    rw [sub_mul,one_mul,mul_assoc,div_mul_cancel₀ _ hD]
    dsimp [D,a,b]
    ring
  have hAxis : (((k*t:ℝ):ℂ)*I)=(k:ℂ)*i := by push_cast; exact mul_assoc _ _ _
  simp only [nativeBishopUnitMobius,nativeUnitCayley,nativeCayleyDenom,Complex.ofReal_one,one_mul]
  change ((1+i)/D-q)/(1-q*((1+i)/D))=(1+(((k*t:ℝ):ℂ)*I))/(1-(((k*t:ℝ):ℂ)*I))
  rw [hAxis,hN,hT,div_div_div_cancel_right₀ hD]
  have hL : a*(1+(k:ℂ)*i)=a+b*i := by rw [mul_add,mul_one,←mul_assoc,hk]
  have hR : a*(1-(k:ℂ)*i)=a-b*i := by rw [mul_sub,mul_one,←mul_assoc,hk]
  rw [←hL,←hR,mul_div_mul_left _ _ ha]

theorem native_bishop_unit_source_cayley_literal (t : ℝ) :
    arc t=CE (nativeUnitCayley 1 ((t:ℂ)*I)) := by
  have hC : nativeCayleyScale 1 2=1 := by norm_num [nativeCayleyScale]
  have hv : (CE).symm ((0,t):P)=(t:ℂ)*I := by
    apply Complex.ext <;> simp [Complex.mul_re,Complex.mul_im]
  change CE (nativeCayleyWorld 1 2 (1:ℂ) ((CE).symm ((0,t):P)))=_
  simp only [nativeCayleyWorld,hC,Complex.ofReal_one,one_mul,hv]

theorem native_bishop_real_mobius_source_intertwines_true_cayley {p : ℝ}
    (hp : |p|<1) (t : ℝ) :
    nativeBishopScaledDiskMobius p 1 (arc t)=arc (nativeBishopRealMobiusPositiveCayleyScale p*t) := by
  rw [native_bishop_unit_source_cayley_literal t,
    native_bishop_unit_source_cayley_literal (nativeBishopRealMobiusPositiveCayleyScale p*t)]
  simp only [nativeBishopScaledDiskMobius,Complex.ofReal_one,one_mul,
    Complex.equivRealProdCLM.symm_apply_apply,native_bishop_unit_mobius_exact_real_axis_cayley hp]

def nativeBishopS3ActualMobiusSourceMove (n : ℕ) : P→P :=
  nativeBishopScaledDiskMobius (pn n) 1

theorem native_bishop_S3_actual_mobius_projection_eq_radial_on_true_moved_source
    (n : ℕ) (z : P) :
    (F).projection n z=(G).projection n (nativeBishopS3ActualMobiusSourceMove n z) := by
  change nativeHoferS3PlaneProjection ((F).filling n z)=
    nativeHoferS3PlaneProjection ((G).filling n (nativeBishopS3ActualMobiusSourceMove n z))
  rw [native_bishop_S3_radial_rows_literal_filling]
  change nativeHoferS3PlaneProjection (CE (((e n:ℝ):ℂ)*B (pn n) ((CE).symm z)))=
    nativeHoferS3PlaneProjection (CE (((e n:ℝ):ℂ)*((CE).symm (CE ((1:ℂ)*B (pn n) ((CE).symm z))))))
  rw [Complex.equivRealProdCLM.symm_apply_apply,one_mul]

theorem native_bishop_S3_true_mobius_boundary_action_density_positive_Cayley_dilation
    (n : ℕ) (t : ℝ) :
    let k := nativeBishopRealMobiusPositiveCayleyScale (pn n)
    nativeHoferOriginalArcContactDensity α ((F).projection n) arc t=
     k*nativeHoferOriginalArcContactDensity α ((G).projection n) arc (k*t) := by
  let k := nativeBishopRealMobiusPositiveCayleyScale (pn n)
  let h := fun s : ℝ=>k*s
  let u := (F).projection n
  let v := (G).projection n
  let A := fun s=>mfderiv IR IS (v∘arc) s
  have hP := (native_bishop_S3_escaping_mobius_parameter_unit_open n).2.2
  have hArc := actual_native_bishop_original_Cayley_seam_arc_positive_orientation
    (show (0:ℝ)<1 by norm_num) (show (0:ℝ)<2 by norm_num) (1:ℂ) norm_one
  have hAt : arc (h t)∈(G).neighborhood n :=
    (G).roundClosed_subset n (show nativeHoferRadiusSq (arc (h t))≤(1:ℝ)^2 from
      (show nativeHoferRadiusSq (arc (h t))=(1:ℝ)^2 from hArc.2.1 (mem_univ (h t))).le)
  have hV := (((G).projection_smooth n _ hAt).contMDiffAt
    (((G).isOpen_neighborhood n).mem_nhds hAt)).mdifferentiableAt (by simp)
  have hE := ((hArc.2.2.2 (h t)).2.hasFDerivAt).hasMFDerivAt
  have hVA := (hV.hasMFDerivAt.comp (h t) hE).mdifferentiableAt
  have hEq : u∘arc=(v∘arc)∘h := by
    funext s
    change (F).projection n (arc s)=(G).projection n (arc (k*s))
    rw [native_bishop_S3_actual_mobius_projection_eq_radial_on_true_moved_source,
      show nativeBishopS3ActualMobiusSourceMove n (arc s)=arc (k*s) from
        native_bishop_real_mobius_source_intertwines_true_cayley hP s]
  have hD : (show ℝ→L[ℝ]E₃ from mfderiv IR IS ((v∘arc)∘h) t)=
      (A (h t)).comp (ContinuousLinearMap.toSpanSingleton ℝ k) :=
    (hVA.hasMFDerivAt.comp t (hasDerivAt_const_mul k).hasFDerivAt.hasMFDerivAt).mfderiv
  have hVal : u (arc t)=v (arc (h t)) := congrFun hEq t
  have hX : mfderiv IR IS (u∘arc) t (1:ℝ)=k • A (h t) (1:ℝ) := by
    rw [hEq]
    have hh := congrArg (fun Λ : ℝ→L[ℝ]E₃=>Λ (1:ℝ)) hD
    change _=A (h t) ((ContinuousLinearMap.toSpanSingleton ℝ k) (1:ℝ)) at hh
    rw [ContinuousLinearMap.toSpanSingleton_apply_one] at hh
    refine hh.trans ?_
    rw [←map_smul]
    congr 1
    simp [smul_eq_mul]
  unfold nativeHoferOriginalArcContactDensity
  change Form.eval₁ α (u (arc t)) (mfderiv IR IS (u∘arc) t (1:ℝ))=
    k*Form.eval₁ α (v (arc (h t))) (A (h t) (1:ℝ))
  rw [hVal,hX]
  let x := A (h t) (1:ℝ)
  let Ξ : E₃ [⋀^Fin 1]→L[ℝ]ℝ := α (v (arc (h t)))
  change Ξ (![k • x])=k*Ξ (![x])
  have h₁ : (![k • x] : Fin 1→E₃)=Function.update (![x]) (0:Fin 1) (k • x) := by
    funext i
    fin_cases i
    simp
  have h₂ : Function.update (![x] : Fin 1→E₃) 0 x=![x] := by
    funext i
    fin_cases i
    simp
  rw [h₁,Ξ.map_update_smul,h₂,smul_eq_mul]

#print axioms native_bishop_unit_mobius_exact_real_axis_cayley
#print axioms native_bishop_real_mobius_source_intertwines_true_cayley
#print axioms native_bishop_S3_actual_mobius_projection_eq_radial_on_true_moved_source
#print axioms native_bishop_S3_true_mobius_boundary_action_density_positive_Cayley_dilation
end CannasHarness.Smooth.Ch11HoferNativeBubble
