import CannasHarness.Chapter11HoferNativeTwoComplexLinesSymplecticOrthogonalization

/-! The genuine normalized exterior square on the two ordered
complex-oriented planes. Its sign is positive in the transverse case. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 7900000
noncomputable section
open Function
namespace CannasHarness.Smooth.Ch11HoferNativeIntersection
open Ch30ActualTopWedge
variable {V : Type*} [AddCommGroup V] [Module ℝ V]
local notation "S" => (Fin 2×Bool)
local notation "Alt" => (V [⋀^S]→ₗ[ℝ]ℝ)

def nativeHoferTwoOrderedPlaneFrame (x X y Y : V) : S→V :=
  fun i=>if i.1=0 then if i.2 then X else x else if i.2 then Y else y
local notation "fr" => nativeHoferTwoOrderedPlaneFrame

omit [AddCommGroup V] [Module ℝ V] in
private theorem update_first_right (x X y Y w : V) :
    update (fr x X y Y) (0,true) w=fr x w y Y := by
  funext p
  obtain ⟨i,a⟩ := p
  fin_cases i <;> cases a <;> simp [nativeHoferTwoOrderedPlaneFrame,Function.update]

omit [AddCommGroup V] [Module ℝ V] in
private theorem update_second_left (x X y Y w : V) :
    update (fr x X y Y) (1,false) w=fr x X w Y := by
  funext p
  obtain ⟨i,a⟩ := p
  fin_cases i <;> cases a <;> simp [nativeHoferTwoOrderedPlaneFrame,Function.update]

omit [AddCommGroup V] [Module ℝ V] in
private theorem update_second_right (x X y Y w : V) :
    update (fr x X y Y) (1,true) w=fr x X y w := by
  funext p
  obtain ⟨i,a⟩ := p
  fin_cases i <;> cases a <;> simp [nativeHoferTwoOrderedPlaneFrame,Function.update]

private theorem second_left_add (A : Alt) (x X y z Y : V) :
    A (fr x X (y+z) Y)=A (fr x X y Y)+A (fr x X z Y) := by
  simpa only [update_second_left] using A.map_update_add (fr x X 0 Y) (1,false) y z

private theorem second_right_add (A : Alt) (x X y Y Z : V) :
    A (fr x X y (Y+Z))=A (fr x X y Y)+A (fr x X y Z) := by
  simpa only [update_second_right] using A.map_update_add (fr x X y 0) (1,true) Y Z

private theorem first_right_smul (A : Alt) (c : ℝ) (x X y Y : V) :
    A (fr x (c • X) y Y)=c*A (fr x X y Y) := by
  simpa only [update_first_right,smul_eq_mul] using A.map_update_smul (fr x 0 y Y) (0,true) c X

private theorem second_left_smul (A : Alt) (c : ℝ) (x X y Y : V) :
    A (fr x X (c • y) Y)=c*A (fr x X y Y) := by
  simpa only [update_second_left,smul_eq_mul] using A.map_update_smul (fr x X 0 Y) (1,false) c y

private theorem second_right_smul (A : Alt) (c : ℝ) (x X y Y : V) :
    A (fr x X y (c • Y))=c*A (fr x X y Y) := by
  simpa only [update_second_right,smul_eq_mul] using A.map_update_smul (fr x X y 0) (1,true) c Y

theorem native_hofer_actual_four_volume_ignores_second_pair_shears
    (A : Alt) (c d : ℝ) (x X y Y : V) :
    A (fr x X (c • x+d • X+y) (c • X-d • x+Y))=A (fr x X y Y) := by
  have hz0 (w : V) : A (fr x X x w)=0 :=
    A.map_eq_zero_of_eq _ (i:=(0,false)) (j:=(1,false)) (by simp [nativeHoferTwoOrderedPlaneFrame]) (by decide)
  have hz1 (w : V) : A (fr x X X w)=0 :=
    A.map_eq_zero_of_eq _ (i:=(0,true)) (j:=(1,false)) (by simp [nativeHoferTwoOrderedPlaneFrame]) (by decide)
  have hz2 (w : V) : A (fr x X w x)=0 :=
    A.map_eq_zero_of_eq _ (i:=(0,false)) (j:=(1,true)) (by simp [nativeHoferTwoOrderedPlaneFrame]) (by decide)
  have hz3 (w : V) : A (fr x X w X)=0 :=
    A.map_eq_zero_of_eq _ (i:=(0,true)) (j:=(1,true)) (by simp [nativeHoferTwoOrderedPlaneFrame]) (by decide)
  simp only [sub_eq_add_neg,←neg_smul,second_left_add,second_left_smul,hz0,hz1,
    second_right_add,second_right_smul,hz2,hz3,mul_zero,add_zero,zero_add]

theorem native_hofer_actual_two_orthogonal_pairs_volume_exact
    (B : LinearMap.BilinForm ℝ V) (hAlt : ∀ v,B v v=0) (x X y Y : V)
    (hxy : B x y=0) (hxY : B x Y=0) (hXy : B X y=0) (hXY : B X Y=0)
    (hp : 0<B x X) (hq : 0<B y Y) :
    actualNormalizedPairedTopWedge B (fr x X y Y)= B x X * B y Y := by
  let p := B x X
  let q := B y Y
  have hPn : p≠0 := hp.ne'
  have hQn : q≠0 := hq.ne'
  have hP1 : p⁻¹*p=1 := inv_mul_cancel₀ hPn
  have hQ1 : q⁻¹*q=1 := inv_mul_cancel₀ hQn
  have hyx : B y x=0 := by rw [native_hofer_actual_alternating_pair_skew B hAlt x y,hxy,neg_zero]
  have hYx : B Y x=0 := by rw [native_hofer_actual_alternating_pair_skew B hAlt x Y,hxY,neg_zero]
  have hyX : B y X=0 := by rw [native_hofer_actual_alternating_pair_skew B hAlt X y,hXy,neg_zero]
  have hYX : B Y X=0 := by rw [native_hofer_actual_alternating_pair_skew B hAlt X Y,hXY,neg_zero]
  have hRp : B X x= -p := native_hofer_actual_alternating_pair_skew B hAlt x X
  have hRq : B Y y= -q := native_hofer_actual_alternating_pair_skew B hAlt y Y
  let n := fr x (p⁻¹ • X) y (q⁻¹ • Y)
  have hCanon (i j : S) : B (n i) (n j)=canonicalPairedSkew (Fin 2) i j := by
    obtain ⟨i,a⟩ := i
    obtain ⟨j,b⟩ := j
    fin_cases i <;> fin_cases j <;> cases a <;> cases b
    · change B x x=0
      exact hAlt _
    · change B x (p⁻¹ • X)=1
      rw [B.smul_right]
      exact hP1
    · change B (p⁻¹ • X) x= -1
      rw [B.smul_left,hRp,mul_neg,hP1]
    · change B (p⁻¹ • X) (p⁻¹ • X)=0
      exact hAlt _
    · change B x y=0
      exact hxy
    · change B x (q⁻¹ • Y)=0
      simp only [B.smul_right,hxY,mul_zero]
    · change B (p⁻¹ • X) y=0
      simp only [B.smul_left,hXy,mul_zero]
    · change B (p⁻¹ • X) (q⁻¹ • Y)=0
      simp only [B.smul_left,B.smul_right,hXY,mul_zero]
    · change B y x=0
      exact hyx
    · change B y (p⁻¹ • X)=0
      simp only [B.smul_right,hyX,mul_zero]
    · change B (q⁻¹ • Y) x=0
      simp only [B.smul_left,hYx,mul_zero]
    · change B (q⁻¹ • Y) (p⁻¹ • X)=0
      simp only [B.smul_left,B.smul_right,hYX,mul_zero]
    · change B y y=0
      exact hAlt _
    · change B y (q⁻¹ • Y)=1
      rw [B.smul_right]
      exact hQ1
    · change B (q⁻¹ • Y) y= -1
      rw [B.smul_left,hRq,mul_neg,hQ1]
    · change B (q⁻¹ • Y) (q⁻¹ • Y)=0
      exact hAlt _
  have hVol : actualNormalizedPairedTopWedge B n=1 :=
    actual_normalized_top_wedge_canonical_evaluation B n hCanon
  have hSX : p • (p⁻¹ • X)=X := by rw [smul_smul,mul_inv_cancel₀ hPn,one_smul]
  have hSY : q • (q⁻¹ • Y)=Y := by rw [smul_smul,mul_inv_cancel₀ hQn,one_smul]
  calc
    _=actualNormalizedPairedTopWedge B (fr x (p • (p⁻¹ • X)) y (q • (q⁻¹ • Y))) := by rw [hSX,hSY]
    _=p*q := by rw [first_right_smul,second_right_smul,show fr x (p⁻¹ • X) y (q⁻¹ • Y)=n from rfl,hVol,mul_one]

theorem native_hofer_actual_transverse_complex_two_plane_positive_volume
    (B : LinearMap.BilinForm ℝ V) (J : V→ₗ[ℝ]V)
    (hAlt : ∀ v,B v v=0) (hSquare : ∀ v,J (J v)= -v)
    (hInv : ∀ v w,B (J v) (J w)=B v w)
    (hPositive : ∀ v,v≠0→0<B v (J v))
    (x y : V) (hx : x≠0) (hTrans : ∀ c d : ℝ,y≠c • x+d • J x) :
    0<actualNormalizedPairedTopWedge B (fr x (J x) y (J y)) := by
  obtain ⟨c,d,z,hy,hJy,hxz,hxJz,hJxz,hJxJz,hp,hq⟩ :=
    native_hofer_actual_transverse_complex_lines_positive_orthogonal_pair B J hAlt hSquare hInv hPositive x y hx hTrans
  have hEq : actualNormalizedPairedTopWedge B (fr x (J x) y (J y))=
      actualNormalizedPairedTopWedge B (fr x (J x) z (J z)) :=
    (congrArg₂ (fun w W=>actualNormalizedPairedTopWedge B (fr x (J x) w W)) hy hJy).trans
      (native_hofer_actual_four_volume_ignores_second_pair_shears _ c d x (J x) z (J z))
  rw [hEq,native_hofer_actual_two_orthogonal_pairs_volume_exact B hAlt x (J x) z (J z) hxz hxJz hJxz hJxJz hp hq]
  exact mul_pos hp hq

#print axioms native_hofer_actual_four_volume_ignores_second_pair_shears
#print axioms native_hofer_actual_two_orthogonal_pairs_volume_exact
#print axioms native_hofer_actual_transverse_complex_two_plane_positive_volume
end CannasHarness.Smooth.Ch11HoferNativeIntersection
