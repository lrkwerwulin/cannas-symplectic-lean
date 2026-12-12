import CannasHarness.Chapter11HoferNativeRoundBoundaryPoissonWeight

/-! A pointwise result about the exact logarithmic formula,
independent of the Green integration theorem. For a fixed interior
pole, the Dirichlet value on the true circle is zero and its
derivative in the actual Euclidean outward unit ray is the
boundary Poisson weight. No distribution identity is assumed. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 14500000
noncomputable section
open Set
namespace CannasHarness.Smooth.Ch11HoferNativeBoundary
open Ch11HoferEnergy Ch11HoferNativeDisk Ch11HoferNativeBubble Ch11HoferCharacteristicDisk
local notation "P" => CylinderModel
local notation "k" => nativeHoferTurn
local notation "radiusSq" => nativeHoferRadiusSq
local notation "dotp" => nativeRoundNormalEval

/-- The sign convention is ΔG=δ before taking the outward derivative.
This is the Cartesian logarithmic expression, with denominator
`|r² - x·conj(y)|²/r²`. Its distributional role is not asserted here. -/
def nativeHoferRoundLogDirichletKernel (r : ℝ) (x y : P) : ℝ :=
  (Real.log (radiusSq (x-y))-
    Real.log (r^2-2*dotp x y+radiusSq x*radiusSq y/r^2))/(2*k)

private theorem native_hofer_round_log_dirichlet_radial_identity
    {r : ℝ} (hr : 0<r) {p : P} (hp : p∈nativeRoundBoundary r) (y : P) (s : ℝ) :
    nativeHoferRoundLogDirichletKernel r (s • p) y=
      (Real.log (s^2*r^2-2*s*dotp p y+radiusSq y)-
       Real.log (r^2-2*s*dotp p y+s^2*radiusSq y))/(2*k) := by
  have hpr : radiusSq p=r^2 := hp
  have hA : radiusSq (s • p-y)=s^2*radiusSq p-2*s*dotp p y+radiusSq y := by
    change (s*p.1-y.1)^2+(s*p.2-y.2)^2=
      s^2*(p.1^2+p.2^2)-2*s*(p.1*y.1+p.2*y.2)+(y.1^2+y.2^2)
    ring
  have hD : dotp (s • p) y=s*dotp p y := by
    change (s*p.1)*y.1+(s*p.2)*y.2=s*(p.1*y.1+p.2*y.2)
    ring
  have hB : radiusSq (s • p)=s^2*radiusSq p := by
    change (s*p.1)^2+(s*p.2)^2=s^2*(p.1^2+p.2^2)
    ring
  have he : s^2*r^2*radiusSq y/r^2=s^2*radiusSq y := by
    field_simp [hr.ne']
  rw [nativeHoferRoundLogDirichletKernel,hA,hD,hB,hpr,he,mul_assoc]

theorem native_hofer_round_log_dirichlet_on_actual_circle
    {r : ℝ} (hr : 0<r) {p : P} (hp : p∈nativeRoundBoundary r) (y : P) :
    nativeHoferRoundLogDirichletKernel r p y=0 := by
  have h := native_hofer_round_log_dirichlet_radial_identity hr hp y 1
  norm_num at h
  exact h

theorem native_hofer_round_log_dirichlet_true_outward_derivative
    {r : ℝ} (hr : 0<r) {p y : P} (hp : p∈nativeRoundBoundary r)
    (hy : y∈nativeHoferRoundDisk r) :
    HasDerivAt (fun t : ℝ=>nativeHoferRoundLogDirichletKernel r
      (p+t • nativeHoferRoundOutwardUnit r p) y)
      (nativeHoferRoundBoundaryPoissonWeight r p y) 0 := by
  let m := dotp p y
  let u := radiusSq y
  let d := radiusSq (y-p)
  let N : ℝ→ℝ := fun s=>s^2*r^2-2*s*m+u
  let D : ℝ→ℝ := fun s=>r^2-2*s*m+s^2*u
  have hpr : radiusSq p=r^2 := hp
  have hY : radiusSq y<r^2 := hy
  have hDist : d=r^2-2*m+u := by
    dsimp [d,m,u]
    rw [←hpr]
    change (y.1-p.1)^2+(y.2-p.2)^2=
      (p.1^2+p.2^2)-2*(p.1*y.1+p.2*y.2)+(y.1^2+y.2^2)
    ring
  have h0 : 0<d := by
    have hNe : y-p≠0 := sub_ne_zero.mpr (by rintro rfl; exact hY.ne hpr)
    dsimp only [d]
    rw [native_hofer_native_radius_sq_eq_euclidean]
    exact sq_pos_of_pos (norm_pos_iff.mpr (fun h=>hNe (Complex.equivRealProdCLM.symm.injective
      (h.trans (map_zero _).symm))))
  have hN : N 1=d := by dsimp [N]; norm_num; exact hDist.symm
  have hD : D 1=d := by dsimp [D]; norm_num; exact hDist.symm
  have hND : HasDerivAt N (2*r^2-2*m) 1 := by
    have h := ((((hasDerivAt_id (1:ℝ)).pow 2).mul_const (r^2)).sub
      (((hasDerivAt_id (1:ℝ)).const_mul 2).mul_const m)).add_const u
    simpa [N] using h
  have hDD : HasDerivAt D (-(2*m)+2*u) 1 := by
    have h := ((((hasDerivAt_id (1:ℝ)).const_mul 2).mul_const m).const_sub (r^2)).add
      (((hasDerivAt_id (1:ℝ)).pow 2).mul_const u)
    simpa [D,Pi.add_def] using h
  have hNl := hND.log (hN.trans_ne h0.ne')
  have hDl := hDD.log (hD.trans_ne h0.ne')
  have hNDl := (hNl.sub hDl).div_const (2*k)
  have hL : HasDerivAt (fun s : ℝ=>(Real.log (N s)-Real.log (D s))/(2*k))
      ((r^2-u)/(k*d)) 1 := by
    have hVal : (((2*r^2-2*m)/N 1-(-(2*m)+2*u)/D 1)/(2*k))= (r^2-u)/(k*d) := by
      rw [hN,hD]
      field_simp [h0.ne',native_hofer_turn_pos.ne']
      ring
    rw [←hVal]
    exact hNDl
  have hRay : HasDerivAt (fun t : ℝ=>1+t/r) (1/r) 0 :=
    ((hasDerivAt_id (0:ℝ)).div_const r).const_add 1
  have hLc : HasDerivAt (fun s : ℝ=>(Real.log (N s)-Real.log (D s))/(2*k))
      ((r^2-u)/(k*d)) (1+(0:ℝ)/r) := by simpa using hL
  have hc' : HasDerivAt (fun t : ℝ=>(Real.log (N (1+t/r))-Real.log (D (1+t/r)))/(2*k))
      (((r^2-u)/(k*d))*(1/r)) 0 := by
    exact hLc.comp (0:ℝ) hRay
  have hray (t : ℝ) : p+t • nativeHoferRoundOutwardUnit r p=(1+t/r) • p := by
    calc
      _=(1:ℝ) • p+(t*r⁻¹) • p := by rw [one_smul,nativeHoferRoundOutwardUnit,smul_smul]
      _=(1+t/r) • p := by rw [←add_smul, div_eq_mul_inv]
  have he : (fun t : ℝ=>nativeHoferRoundLogDirichletKernel r
      (p+t • nativeHoferRoundOutwardUnit r p) y)=
      fun t : ℝ=>(Real.log (N (1+t/r))-Real.log (D (1+t/r)))/(2*k) := by
    funext t
    rw [hray,native_hofer_round_log_dirichlet_radial_identity hr hp]
  have hWeight : nativeHoferRoundBoundaryPoissonWeight r p y=((r^2-u)/(k*d))*(1/r) := by
    change (r^2-u)/(k*r*d)=((r^2-u)/(k*d))*(1/r)
    field_simp [h0.ne',hr.ne',native_hofer_turn_pos.ne']
  rw [he,hWeight]
  exact hc'

#print axioms native_hofer_round_log_dirichlet_on_actual_circle
#print axioms native_hofer_round_log_dirichlet_true_outward_derivative
end CannasHarness.Smooth.Ch11HoferNativeBoundary
