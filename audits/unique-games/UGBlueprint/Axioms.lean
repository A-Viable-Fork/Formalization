-- Role: prints the axioms of the audited theorem and of the blueprint's conclusion. theorem11 must
-- show only the standard three; ugHard must show sorryAx too, through its two floors.
import UGBlueprint.Hardness
import UGBlueprint.Encoding
#print axioms OAI.UniqueGamesTheorem.theorem11
#print axioms Formalization.Audit.UniqueGames.cookLevin
#print axioms Formalization.Audit.UniqueGames.polyComputable_comp
#print axioms Formalization.Audit.UniqueGames.ugHard
#print axioms Formalization.Audit.UniqueGames.gameBits_injective
