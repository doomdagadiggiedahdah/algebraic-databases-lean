// Headless CQL runner: runs one .cql program and writes an HTML page in the same
// shape as catdata.cql.exp.AqlExamples (instance tables + commands + error), plus
// each instance's type algebra (Skolems and equations) in a <pre> block.
// Usage: java --add-opens java.base/java.lang=ALL-UNNAMED -cp CQL-dev-all.jar RunCql.java in.cql out.html
import catdata.Program;
import catdata.Util;
import catdata.cql.*;
import catdata.cql.exp.*;
import java.io.*;

public class RunCql {
  @SuppressWarnings({"rawtypes", "unchecked"})
  public static void main(String[] args) throws Exception {
    String src = Util.readFile(new FileReader(new File(args[0])));
    StringBuilder sb = new StringBuilder("<!DOCTYPE html><html><body>");
    try {
      Program<Exp<?>> prog = AqlParserFactory.getParser().parseProgram(src);
      AqlMultiDriver dr = new AqlMultiDriver(prog, null);
      dr.start();
      if (dr.env.exn != null) {
        dr.env.exn.printStackTrace();
        sb.append("<hr/><h3>error</h3><pre>").append(AqlInACan.strip(String.valueOf(dr.env.exn.getMessage()))).append("</pre>");
      } else {
        for (String k : Util.alphabetical(dr.env.defs.insts.keySet())) {
          Instance i = (Instance) dr.env.defs.insts.get(k);
          sb.append("<hr/><h3>instance ").append(k).append("</h3>");
          sb.append(AqlInACan.toHtml(dr.env, i));
          sb.append("<h4>talg ").append(k).append("</h4><pre class=\"talg\">")
            .append(AqlInACan.strip(i.algebra().talg().toString())).append("</pre>");
        }
        for (String k : Util.alphabetical(dr.env.defs.ps.keySet())) {
          sb.append("<hr/><h3>command ").append(k).append("</h3><pre>")
            .append(AqlInACan.strip(dr.env.defs.ps.get(k).toString())).append("</pre>");
        }
      }
    } catch (Throwable e) {
      e.printStackTrace();
      sb.append("<hr/><h3>error</h3><pre>").append(AqlInACan.strip(String.valueOf(e.getMessage()))).append("</pre>");
    }
    sb.append("</body></html>");
    Util.writeFile(sb.toString(), args[1]);
    System.exit(0);
  }
}
