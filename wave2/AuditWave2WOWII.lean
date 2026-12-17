import WOWII_137_proof
import WOWII_157_proof
import WOWII_169_proof
import WOWII_392f_disproof
import WOWII_395a_disproof
import WOWII_399c_disproof

/-!
# Wave 2 type checks and axiom audit (WOWII statements)

Each `audit` theorem states that the delivered theorem has definitionally the type of the
statement in formal-conjectures at commit e7cc25ef, or its negation for a disproof.
The three disproofs are checked at every universe level.
-/

theorem audit137 : type_of% @WrittenOnTheWallII.GraphConjecture137.conjecture137 := @FC137.proof137
theorem audit157 : type_of% @WrittenOnTheWallII.GraphConjecture157.conjecture157 := @FC157.proof157
theorem audit169 : type_of% @WrittenOnTheWallII.GraphConjecture169.conjecture169 := @FC169.proof169
theorem audit392f.{u} : ¬ (type_of% @WrittenOnTheWallII.GraphConjecture392f.conjecture392f.{u}) := Family392f.disproof.{u}
theorem audit395a.{u} : ¬ (type_of% @WrittenOnTheWallII.GraphConjecture395a.conjecture395a.{u}) := Counter395a.disproof.{u}
theorem audit399c.{u} : ¬ (type_of% @WrittenOnTheWallII.GraphConjecture399c.conjecture399c.{u}) := Counter399c.disproof.{u}

#print axioms FC137.proof137
#print axioms FC157.proof157
#print axioms FC169.proof169
#print axioms Family392f.disproof
#print axioms Counter395a.disproof
#print axioms Counter399c.disproof
#print axioms audit137
#print axioms audit157
#print axioms audit169
#print axioms audit392f
#print axioms audit395a
#print axioms audit399c
