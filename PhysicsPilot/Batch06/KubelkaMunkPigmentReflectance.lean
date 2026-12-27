import Mathlib.Tactic

/-! Mineral pigment diffuse reflectance, Minerals 11 (2021) 626, Eq (3). Semi-infinite two-flux approximation, positive reflectance no greater than one. https://www.mdpi.com/2075-163X/11/6/626 -/
namespace PhysicsBatch06.KubelkaMunkPigmentReflectance
noncomputable def ratio (R:ℝ):ℝ := (1-R)^2/(2*R)
theorem difference (u v:ℝ) (hu:0<u) (hv:0<v) :
    ratio u-ratio v=(v-u)*(1-u*v)/(2*u*v) := by
  unfold ratio
  field_simp [hu.ne',hv.ne']
  ring
theorem strict_anti (u v:ℝ) (hu:0<u) (huv:u<v) (hv:v≤1) :
    ratio v<ratio u := by
  have hv0:0<v := by linarith
  have hu1:u<1 := by linarith
  have hprod:u*v<1 := calc
    u*v ≤ u*1 := by gcongr
    _ < 1 := by simpa
  have huvp:0<v-u := sub_pos.mpr huv
  have hpp:0<1-u*v := sub_pos.mpr hprod
  have hp:0<(v-u)*(1-u*v)/(2*u*v) := by positivity
  rw [← difference u v hu hv0] at hp
  linarith
theorem inverse_quadratic (R x:ℝ) (hR:0<R) (model:x=ratio R) :
    R^2-2*(1+x)*R+1=0 := by
  unfold ratio at model
  have hm := (eq_div_iff (show 2*R≠0 by positivity)).1 model
  linarith
theorem unique_ratio (u v:ℝ) (hu:0<u) (hv:0<v) (hu':u≤1) (hv':v≤1)
    (h:ratio u=ratio v) : u=v := by
  rcases lt_trichotomy u v with hlt|he|hgt
  · exact False.elim ((ne_of_lt (strict_anti u v hu hlt hv')) h.symm)
  · exact he
  · exact False.elim ((ne_of_lt (strict_anti v u hv hgt hu')) h)
#print axioms difference
#print axioms strict_anti
#print axioms inverse_quadratic
#print axioms unique_ratio
end PhysicsBatch06.KubelkaMunkPigmentReflectance
